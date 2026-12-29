"""The subscriptions of a node across a reorg and a growing pool, through a sequence of chains."""

import json
from typing import Any, Final

from ethlib.cryptography import secp256k1
from ethlib.execution import rpc
from json_values import as_object, parse
from raising import raises

from .chain import POOL_KEY, block_hash, pool_transfer, replay_chain, request_text

# Blocks 58 to 60 leave in the shorter chain, and 58 and 59 hold one and five logs.
LOG_FILTER: Final = {"fromBlock": "0x3a"}


def _step(
    length: int, arrivals: list[dict[str, Any]], requests: list[tuple[str, list[object]]]
) -> rpc.SubscriptionStep:
    """A step on the first blocks of the test chain, up to length, with no safe or final block."""
    chain = replay_chain().blocks[:length]
    return rpc.SubscriptionStep(
        blocks=chain,
        forkchoice=(block_hash(chain[-1]), bytes(32), bytes(32)),
        arrivals=[json.dumps(tx) for tx in arrivals],
        requests=[request_text(method, params) for method, params in requests],
    )


def _run(
    steps: list[rpc.SubscriptionStep],
) -> list[tuple[list[dict[str, Any]], list[dict[str, Any]]]]:
    """The notifications and the responses of each step, as objects."""
    chain = replay_chain()
    out = rpc.serve_subscriptions(
        chain.config, chain.state, chain.network_id, steps, check_seal=False
    )
    return [
        (
            [as_object(parse(text)) for text in notes],
            [as_object(parse(text)) for text in answers if text is not None],
        )
        for notes, answers in out
    ]


def _results(notes: list[dict[str, Any]], subscription: str) -> list[Any]:
    """The results of the notifications of one subscription, in order."""
    assert all(note["method"] == "eth_subscription" and "id" not in note for note in notes)
    return [
        note["params"]["result"] for note in notes if note["params"]["subscription"] == subscription
    ]


def test_subscriptions_across_a_reorg() -> None:
    """Heads and logs follow the chain: logs that leave come back removed, then added again."""
    full = len(replay_chain().blocks)
    hashes = ["0x" + block_hash(block).hex() for block in replay_chain().blocks[full - 3 :]]
    (none, install), (removed, _), (added, compare) = _run(
        [
            _step(
                full,
                [],
                [
                    ("eth_subscribe", ["newHeads"]),
                    ("eth_subscribe", ["logs", LOG_FILTER]),
                    ("eth_getLogs", [LOG_FILTER]),
                ],
            ),
            _step(full - 3, [], []),
            _step(full, [], [("eth_getHeaderByHash", [h]) for h in hashes]),
        ]
    )
    assert none == []
    assert [answer["result"] for answer in install[:2]] == ["0x0", "0x1"]
    logs = install[2]["result"]
    assert len(logs) == 6
    # The shorter chain: no block enters, and the logs of the blocks that left come removed.
    assert _results(removed, "0x0") == []
    assert _results(removed, "0x1") == [{**log, "removed": True} for log in logs]
    # The full chain again: the three headers in order, and the same logs added.
    assert _results(added, "0x0") == [answer["result"] for answer in compare]
    assert _results(added, "0x1") == logs


def test_pending_transactions_and_cancel() -> None:
    """Each arrival in the pool notifies once, and a cancel stops the notifications."""
    full = len(replay_chain().blocks)
    first, first_hash = pool_transfer(0)
    second, second_hash = pool_transfer(1)
    steps = _run(
        [
            _step(
                full,
                [first],
                [
                    ("eth_subscribe", ["newPendingTransactions"]),
                    ("eth_subscribe", ["newPendingTransactions", True]),
                ],
            ),
            _step(full, [first, second], [("eth_unsubscribe", ["0x0"])]),
            _step(full, [first, second], [("eth_unsubscribe", ["0x0"])]),
            _step(full, [first, second, pool_transfer(2)[0]], []),
        ]
    )
    (none, _), (grown, cancel), (same, again), (after, _) = steps
    # An arrival before the subscription is never notified.
    assert none == []
    assert _results(grown, "0x0") == [second_hash]
    (full_object,) = _results(grown, "0x1")
    assert full_object["hash"] == second_hash
    assert full_object["nonce"] == "0x1"
    # Outside a block, the sender is recovered and the gas price is the maximum fee per gas.
    assert full_object["from"] == "0x" + secp256k1.address(POOL_KEY).hex()
    assert full_object["gasPrice"] == hex(10**9)
    for field in ("blockHash", "blockNumber", "blockTimestamp", "transactionIndex"):
        assert full_object[field] is None
    assert first_hash not in json.dumps(grown)
    # The first cancel finds the subscription, the second does not.
    assert cancel[0]["result"] is True
    assert again[0]["result"] is False
    # No change, no notification; after the cancel only the other subscription notifies.
    assert same == []
    assert _results(after, "0x0") == []
    assert len(_results(after, "0x1")) == 1


def test_receipts_of_each_block_that_enters() -> None:
    """A receipts subscription pushes the receipts of each block that enters, kept to its hashes."""
    full = len(replay_chain().blocks)
    numbers = [hex(n) for n in range(full - 3, full)]
    ((_, receipts),) = _run([_step(full, [], [("eth_getBlockReceipts", [n]) for n in numbers])])
    expected = [answer["result"] for answer in receipts]
    # One receipt of the middle block, and one hash that no block holds.
    wanted = [expected[1][0]["transactionHash"], "0x" + bytes(32).hex()]
    _, (added, _) = _run(
        [
            _step(
                full - 3,
                [],
                [
                    ("eth_subscribe", ["transactionReceipts"]),
                    ("eth_subscribe", ["transactionReceipts", {"transactionHashes": wanted}]),
                ],
            ),
            _step(full, [], []),
        ]
    )
    # One notification per block that enters with receipts, in order.
    assert _results(added, "0x0") == [block for block in expected if block]
    # A block with no receipt of the given hashes sends nothing.
    assert _results(added, "0x1") == [[expected[1][0]]]


def test_bad_parameters() -> None:
    """Malformed calls of both methods are refused with invalid parameters."""
    full = len(replay_chain().blocks)
    ((_, answers),) = _run(
        [
            _step(
                full,
                [],
                [
                    ("eth_subscribe", ["syncing"]),
                    ("eth_subscribe", ["logs"]),
                    ("eth_subscribe", ["newPendingTransactions", "yes"]),
                    ("eth_subscribe", ["newHeads", {}]),
                    ("eth_subscribe", ["transactionReceipts", {"transactionHashes": None}]),
                    ("eth_subscribe", []),
                    ("eth_unsubscribe", []),
                ],
            )
        ]
    )
    assert [answer["error"]["code"] for answer in answers] == [-32602] * 7


def test_empty_filters() -> None:
    """The empty logs filter matches every log, and an empty list of hashes keeps every receipt."""
    full = len(replay_chain().blocks)
    numbers = [hex(n) for n in range(full - 3, full)]
    receipts: list[tuple[str, list[object]]] = [("eth_getBlockReceipts", [n]) for n in numbers]
    (_, answers), (removed, _), (added, _) = _run(
        [
            _step(full, [], [("eth_subscribe", ["logs", {}]), ("eth_getLogs", [LOG_FILTER])]),
            _step(
                full - 3,
                [],
                [("eth_subscribe", ["transactionReceipts", {"transactionHashes": []}]), *receipts],
            ),
            _step(full, [], []),
        ]
    )
    logs = answers[1]["result"]
    assert _results(removed, "0x0") == [{**log, "removed": True} for log in logs]
    ((_, full_receipts),) = _run([_step(full, [], receipts)])
    expected = [answer["result"] for answer in full_receipts]
    assert _results(added, "0x1") == [block for block in expected if block]


def test_a_pool_transaction_without_a_sender_is_refused() -> None:
    """A pool transaction whose signature names no sender is a bad input of the step."""
    tx, _ = pool_transfer(0)
    bad = tx | {"r": "0x0"}
    full = len(replay_chain().blocks)
    with raises(rpc.RpcError, "pool: pool transaction: the sender is not recovered") as error:
        _run([_step(full, [bad], [])])
    assert error.value.code == 32602


def test_arrivals_that_do_not_grow_are_refused() -> None:
    """The arrivals of a step must extend those of the step before it."""
    first, _ = pool_transfer(0)
    second, _ = pool_transfer(1)
    full = len(replay_chain().blocks)
    with raises(rpc.RpcError, "pool: the arrivals do not extend those of the step before") as error:
        _run([_step(full, [first], []), _step(full, [second], [])])
    assert error.value.code == 32602
