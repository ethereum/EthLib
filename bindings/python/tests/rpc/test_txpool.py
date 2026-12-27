"""The methods of ethereum/execution-apis that read a pool, built by hand or from fixtures."""

import json
from dataclasses import replace
from functools import cache
from typing import Any, Final

from hypothesis import given, settings, strategies as st

from ethlib.cryptography import secp256k1
from ethlib.cryptography.keccak import keccak256
from ethlib.execution import rpc
from ethlib.serialization import rlp
from raising import raises

from .chain import (
    FIXTURES,
    POOL_KEY,
    ReplayChain,
    block_hash,
    genesis_state,
    pool_transfer,
    read_fixture,
    replay_chain,
    scalar,
    synthetic_genesis,
)

# The fixture of txpool_content: five transactions of three senders, all listed as pending.
CONTENT: Final = read_fixture(FIXTURES / "txpool_content" / "get-content.io")

# The fixture of txpool_status, whose counts come from another pool than that of the content.
STATUS: Final = read_fixture(FIXTURES / "txpool_status" / "get-status.io")

# The fixture of txpool_contentFrom, for an address with no transaction in the pool.
CONTENT_FROM: Final = read_fixture(FIXTURES / "txpool_contentFrom" / "get-content-from-address.io")

# The fixtures of eth_getTransactionByHash, two of them for hashes that no block holds.
LOOKUPS: Final = [
    exchange
    for path in sorted((FIXTURES / "eth_getTransactionByHash").glob("*.io"))
    for exchange in read_fixture(path).exchanges
]

# The sender of the content fixture with nonces 1, 2 and 3; its account has nonce 0 at the head.
SENDER: Final = "0x0c2c51a0990aee1d73c1228de158688341557508"


def _pool_objects() -> list[dict[str, Any]]:
    """The transaction objects of the content fixture, by sender, then by nonce."""
    result = CONTENT.exchanges[0].response["result"]
    assert result["queued"] == {}
    return [
        tx
        for by_nonce in result["pending"].values()
        for _, tx in sorted(by_nonce.items(), key=lambda item: int(item[0]))
    ]


def _genesis_chain(state: bytes) -> ReplayChain:
    """The configuration of the test chain with a synthetic genesis block of a state alone."""
    chain = replay_chain()
    fork = chain.blocks[0][0]
    genesis = (fork, synthetic_genesis(fork, state))
    head = block_hash(genesis)
    return replace(chain, state=state, blocks=(genesis,), forkchoice=(head, head, head))


@cache
def _empty_genesis() -> ReplayChain:
    """The test chain cut to a genesis block with no account."""
    return _genesis_chain(genesis_state({}))


def _serve(
    pool: list[dict[str, Any]], requests: list[str], chain: ReplayChain | None = None
) -> list[dict[str, Any]]:
    """The responses of a chain, the whole test chain by default, with a pool to requests."""
    if chain is None:
        chain = replay_chain()
    texts = rpc.serve_pool(
        chain.config,
        chain.state,
        chain.blocks,
        chain.forkchoice,
        chain.network_id,
        [json.dumps(tx) for tx in pool],
        requests,
        check_seal=False,
    )
    responses = []
    for text in texts:
        assert text is not None
        responses.append(json.loads(text))
    return responses


def _request(method: str, params: list[Any]) -> str:
    """The text of a request with identifier 1."""
    return json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params})


def _lower_keys(by_address: dict[str, Any]) -> dict[str, Any]:
    """A map by address with lowercase keys, since the schema allows both cases of hex digits."""
    return {address.lower(): by_nonce for address, by_nonce in by_address.items()}


def test_content_of_the_fixture_pool() -> None:
    """The transactions of the content fixture split by the nonces of their senders at the head.

    The fixture checks the schema only, and its node listed nonces 1 to 3 of SENDER as pending.
    """
    (exchange,) = CONTENT.exchanges
    (got,) = _serve(_pool_objects(), [exchange.request])
    expected = _lower_keys(exchange.response["result"]["pending"])
    assert got["id"] == exchange.response["id"]
    # At the head the account of SENDER has nonce 0, so its nonces 1 to 3 wait for nonce 0.
    assert got["result"]["queued"] == {SENDER: expected.pop(SENDER)}
    assert got["result"]["pending"] == expected


def test_status_counts_the_content() -> None:
    """The status of a pool has the fields of the fixture and counts the listed transactions."""
    (exchange,) = STATUS.exchanges
    (got,) = _serve(_pool_objects(), [exchange.request])
    assert set(got["result"]) == set(exchange.response["result"])
    assert got["result"] == {"pending": "0x2", "queued": "0x3"}


def test_content_from_fixture() -> None:
    """An address with no transaction in the pool has no pending and no queued transaction."""
    (exchange,) = CONTENT_FROM.exchanges
    (got,) = _serve(_pool_objects(), [exchange.request])
    assert got["result"] == exchange.response["result"]


@settings(max_examples=25, deadline=None)
@given(st.lists(st.integers(min_value=0, max_value=7), max_size=6))
def test_pending_nonces_run_from_the_account_nonce(nonces: list[int]) -> None:
    """The pending nonces run from 0 without a gap in the pool, and the other nonces queue."""
    sender = "0x" + secp256k1.address(POOL_KEY).hex()
    pool = [pool_transfer(nonce, value=index)[0] for index, nonce in enumerate(nonces)]
    # POOL_KEY has nonce 0 at every block of the chain, so a genesis block spares a replay per pool.
    # The split ignores the fork, and Homestead and Glamsterdam both accept a legacy transfer.
    (got,) = _serve(pool, [_request("txpool_contentFrom", [sender])], _empty_genesis())
    run = 0
    while run in nonces:
        run += 1
    assert sorted(got["result"]["pending"], key=int) == [str(n) for n in range(run)]
    assert sorted(got["result"]["queued"], key=int) == [
        str(n) for n in sorted(set(nonces)) if n > run
    ]


def test_the_first_transaction_of_a_nonce_is_listed() -> None:
    """Of two transactions with the same sender and nonce, the pool lists the first."""
    sender = "0x" + secp256k1.address(POOL_KEY).hex()
    first, second = pool_transfer(0, value=1)[0], pool_transfer(0, value=2)[0]
    (got,) = _serve([first, second], [_request("txpool_contentFrom", [sender])])
    assert got["result"]["pending"]["0"]["value"] == "0x1"
    assert got["result"]["queued"] == {}


def test_status_takes_no_parameter() -> None:
    """A parameter to the status is an invalid parameter."""
    (got,) = _serve(_pool_objects(), [_request("txpool_status", [1])])
    assert got["error"]["code"] == -32602


def test_a_gap_queues_the_nonces_after_it() -> None:
    """With nonces 0, 1, 2 and 4 of an account at nonce 0, three are pending and one is queued."""
    pool = [pool_transfer(nonce)[0] for nonce in (0, 1, 2, 4)]
    (got,) = _serve(pool, [_request("txpool_status", [])])
    assert got["result"] == {"pending": "0x3", "queued": "0x1"}


def test_nonce_gap_at_genesis_and_at_the_head() -> None:
    """A gap and a duplicate give the same split at a genesis block and at the head of the chain."""
    sender = "0x" + secp256k1.address(POOL_KEY).hex()
    pool = [pool_transfer(nonce, value=index)[0] for index, nonce in enumerate((1, 0, 1, 4))]
    requests = [_request("txpool_contentFrom", [sender])]
    (got,) = _serve(pool, requests)
    # Nonces 0 and 1 run from the account nonce 0, the first transaction of nonce 1 has value 0.
    assert sorted(got["result"]["pending"], key=int) == ["0", "1"]
    assert got["result"]["pending"]["1"]["value"] == "0x0"
    assert list(got["result"]["queued"]) == ["4"]
    assert _serve(pool, requests, _empty_genesis()) == [got]


def test_pending_nonces_run_from_a_nonce_of_the_state() -> None:
    """With the account at nonce 3, nonces 3 and 4 are pending, 6 is queued and 2 is not listed."""
    sender = "0x" + secp256k1.address(POOL_KEY).hex()
    chain = _genesis_chain(genesis_state({sender: {"nonce": 3}}))
    pool = [pool_transfer(nonce)[0] for nonce in (2, 3, 4, 6)]
    (got,) = _serve(pool, [_request("txpool_contentFrom", [sender])], chain)
    assert sorted(got["result"]["pending"], key=int) == ["3", "4"]
    assert list(got["result"]["queued"]) == ["6"]


def test_a_lookup_by_hash_finds_a_pool_transaction() -> None:
    """A lookup by hash gives a pending or a queued transaction as the pool lists it."""
    sender = "0x" + secp256k1.address(POOL_KEY).hex()
    # Nonce 1 is missing, so nonce 2 is queued.
    (pending, pending_hash), (queued, queued_hash) = pool_transfer(0), pool_transfer(2)
    requests = [_request("txpool_contentFrom", [sender])]
    requests += [_request("eth_getTransactionByHash", [h]) for h in (pending_hash, queued_hash)]
    listed, first, second = (got["result"] for got in _serve([pending, queued], requests))
    assert (first["hash"], second["hash"]) == (pending_hash, queued_hash)
    assert first == listed["pending"]["0"]
    assert second == listed["queued"]["2"]


def test_a_lookup_by_hash_finds_a_transaction_that_the_content_leaves_out() -> None:
    """A lookup by hash finds a transaction of the pool that the content leaves out.

    Of two transactions with the same sender and nonce, `txpool_content` lists only the first.
    """
    sender = "0x" + secp256k1.address(POOL_KEY).hex()
    kept, kept_hash = pool_transfer(0, value=1)
    left_out, left_out_hash = pool_transfer(0, value=2)
    requests = [_request("txpool_contentFrom", [sender])]
    requests += [_request("eth_getTransactionByHash", [left_out_hash])]
    listed, found = _serve([kept, left_out], requests)
    assert listed["result"]["pending"]["0"]["hash"] == kept_hash
    assert listed["result"]["queued"] == {}
    assert found["result"]["hash"] == left_out_hash
    assert found["result"]["value"] == "0x2"


def test_a_lookup_by_hash_names_the_block_before_the_pool() -> None:
    """With the transactions of the fixtures in the pool too, each lookup answers its fixture."""
    answers = [exchange.response for exchange in LOOKUPS]
    # The reader of a pool transaction ignores the fields of its block.
    pool = [answer["result"] for answer in answers if answer["result"] is not None]
    assert _serve(pool, [exchange.request for exchange in LOOKUPS]) == answers


def _typed(type_: int, fields: list[rlp.Item]) -> tuple[bytes, dict[str, str]]:
    """A typed transaction of POOL_KEY with its fields, signed, and the fields of its signature."""
    signature = secp256k1.sign(POOL_KEY, keccak256(bytes([type_]) + rlp.encode(fields)))
    r, s, v = signature[:32], signature[32:64], signature[64]
    raw = bytes([type_]) + rlp.encode(fields + [scalar(v), r.lstrip(b"\0"), s.lstrip(b"\0")])
    r_hex, s_hex = hex(int.from_bytes(r, "big")), hex(int.from_bytes(s, "big"))
    return raw, {"yParity": hex(v), "v": hex(v), "r": r_hex, "s": s_hex}


def test_blob_and_set_code_transactions_list_their_fields() -> None:
    """A blob and a set-code transaction list their fields, with the gas price at the fee cap."""
    chain_id = int(replay_chain().config["chainId"])
    to, delegate = bytes(19) + b"\x01", bytes(19) + b"\x02"
    versioned = b"\x01" + bytes(31)

    # Chain, nonce, priority fee 1, maximum fee 10 gwei, gas 100000, recipient, no value, no input.
    def head(nonce: int) -> list[rlp.Item]:
        fees = [scalar(1), scalar(10**10), scalar(100_000)]
        return [scalar(chain_id), scalar(nonce), *fees, to, b"", b"", []]

    blob, blob_signature = _typed(3, [*head(0), scalar(7), [versioned]])
    # The pool does not check an authorization, so any signature values serve.
    authorization: list[rlp.Item] = [scalar(chain_id), delegate, b"", b"", b"\x01", b"\x02"]
    set_code, code_signature = _typed(4, [*head(1), [authorization]])
    common: dict[str, Any] = {
        "chainId": hex(chain_id),
        "maxPriorityFeePerGas": "0x1",
        "maxFeePerGas": hex(10**10),
    }
    common |= {"gas": hex(100_000), "to": "0x" + to.hex(), "value": "0x0", "input": "0x"}
    common |= {"accessList": []}
    blob_object = common | blob_signature | {"type": "0x3", "nonce": "0x0"}
    blob_object |= {"maxFeePerBlobGas": "0x7", "blobVersionedHashes": ["0x" + versioned.hex()]}
    code_object = common | code_signature | {"type": "0x4", "nonce": "0x1"}
    code_object["authorizationList"] = [
        {"chainId": hex(chain_id), "address": "0x" + delegate.hex(), "nonce": "0x0"}
        | {"yParity": "0x0", "r": "0x1", "s": "0x2"}
    ]
    sender = "0x" + secp256k1.address(POOL_KEY).hex()
    (got,) = _serve([blob_object, code_object], [_request("txpool_contentFrom", [sender])])
    pending = got["result"]["pending"]
    # Outside a block the block fields are null and the gas price is the most fee per gas.
    listed = dict.fromkeys(["blockHash", "blockNumber", "blockTimestamp", "transactionIndex"])
    listed |= {"from": sender, "gasPrice": hex(10**10)}
    for nonce, raw, sent in (("0", blob, blob_object), ("1", set_code, code_object)):
        assert pending[nonce] == sent | listed | {"hash": "0x" + keccak256(raw).hex()}


def test_a_pool_transaction_without_a_sender_is_refused() -> None:
    """A pool transaction whose signature names no sender is a bad input, not a node error."""
    bad = pool_transfer(0)[0] | {"r": "0x0"}
    with raises(rpc.RpcError, "pool: pool transaction: the sender is not recovered") as error:
        _serve([bad], [_request("txpool_status", [])])
    assert error.value.code == 32602
