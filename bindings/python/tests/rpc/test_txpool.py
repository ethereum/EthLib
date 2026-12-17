"""The txpool methods of ethereum/execution-apis over pools built by hand and from fixtures."""

import json
from typing import Any, Final

from hypothesis import given, settings, strategies as st

from ethlib.cryptography import secp256k1
from ethlib.cryptography.keccak import keccak256
from ethlib.execution import rpc
from ethlib.serialization import rlp
from raising import raises

from .chain import FIXTURES, read_fixture, replay_chain, scalar

# The fixture of txpool_content: five transactions of three senders, all listed as pending.
CONTENT: Final = read_fixture(FIXTURES / "txpool_content" / "get-content.io")

# The fixture of txpool_status, whose counts come from another pool than that of the content.
STATUS: Final = read_fixture(FIXTURES / "txpool_status" / "get-status.io")

# The fixture of txpool_contentFrom, for an address with no transaction in the pool.
CONTENT_FROM: Final = read_fixture(FIXTURES / "txpool_contentFrom" / "get-content-from-address.io")

# The sender of the content fixture with nonces 1, 2 and 3; its account has nonce 0 at the head.
SENDER: Final = "0x0c2c51a0990aee1d73c1228de158688341557508"

# A key whose account does not exist on the test chain, so its next nonce is 0.
KEY: Final = bytes(31) + b"\x07"


def _pool_objects() -> list[dict[str, Any]]:
    """The transaction objects of the content fixture, by sender, then by nonce."""
    result = CONTENT.exchanges[0].response["result"]
    assert result["queued"] == {}
    return [
        tx
        for by_nonce in result["pending"].values()
        for _, tx in sorted(by_nonce.items(), key=lambda item: int(item[0]))
    ]


def _serve(pool: list[dict[str, Any]], requests: list[str]) -> list[dict[str, Any]]:
    """The responses of the test chain with a pool to requests."""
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


def _legacy(nonce: int, value: int = 0) -> dict[str, Any]:
    """A legacy transaction of KEY without a chain, signed, as a transaction object."""
    to = bytes(19) + b"\x01"
    fields = [nonce, 10**9, 21_000, to, value, b""]
    items = [b if isinstance(b, bytes) else _int_bytes(b) for b in fields]
    signature = secp256k1.sign(KEY, keccak256(rlp.encode(items)))
    r, s, v = signature[:32], signature[32:64], signature[64]
    return {
        "type": "0x0",
        "nonce": hex(nonce),
        "gasPrice": hex(10**9),
        "gas": hex(21_000),
        "to": "0x" + to.hex(),
        "value": hex(value),
        "input": "0x",
        "v": hex(27 + v),
        "r": hex(int.from_bytes(r, "big")),
        "s": hex(int.from_bytes(s, "big")),
    }


def _int_bytes(n: int) -> bytes:
    """The big-endian bytes of a number without leading zeros, as RLP writes a scalar."""
    return n.to_bytes((n.bit_length() + 7) // 8, "big")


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
    sender = "0x" + secp256k1.address(KEY).hex()
    pool = [_legacy(nonce, value=index) for index, nonce in enumerate(nonces)]
    (got,) = _serve(pool, [_request("txpool_contentFrom", [sender])])
    run = 0
    while run in nonces:
        run += 1
    assert sorted(got["result"]["pending"], key=int) == [str(n) for n in range(run)]
    assert sorted(got["result"]["queued"], key=int) == [
        str(n) for n in sorted(set(nonces)) if n > run
    ]


def test_the_first_transaction_of_a_nonce_is_listed() -> None:
    """Of two transactions with the same sender and nonce, the pool lists the first."""
    sender = "0x" + secp256k1.address(KEY).hex()
    first, second = _legacy(0, value=1), _legacy(0, value=2)
    (got,) = _serve([first, second], [_request("txpool_contentFrom", [sender])])
    assert got["result"]["pending"]["0"]["value"] == "0x1"
    assert got["result"]["queued"] == {}


def test_status_takes_no_parameter() -> None:
    """A parameter to the status is an invalid parameter."""
    (got,) = _serve(_pool_objects(), [_request("txpool_status", [1])])
    assert got["error"]["code"] == -32602


def test_a_gap_queues_the_nonces_after_it() -> None:
    """With nonces 0, 1, 2 and 4 of an account at nonce 0, three are pending and one is queued."""
    pool = [_legacy(nonce) for nonce in (0, 1, 2, 4)]
    (got,) = _serve(pool, [_request("txpool_status", [])])
    assert got["result"] == {"pending": "0x3", "queued": "0x1"}


def _typed(type_: int, fields: list[rlp.Item]) -> tuple[bytes, dict[str, str]]:
    """A typed transaction of KEY with its fields, signed, and the fields of its signature."""
    signature = secp256k1.sign(KEY, keccak256(bytes([type_]) + rlp.encode(fields)))
    r, s, v = signature[:32], signature[32:64], signature[64]
    raw = bytes([type_]) + rlp.encode(fields + [_int_bytes(v), r.lstrip(b"\0"), s.lstrip(b"\0")])
    r_hex, s_hex = hex(int.from_bytes(r)), hex(int.from_bytes(s))
    return raw, {"yParity": hex(v), "v": hex(v), "r": r_hex, "s": s_hex}


def test_blob_and_set_code_transactions_list_their_fields() -> None:
    """A blob and a set-code transaction list their fields, with the gas price at the fee cap."""
    chain_id = int(replay_chain().config["chainId"])
    to, delegate = bytes(19) + b"\x01", bytes(19) + b"\x02"
    versioned = b"\x01" + bytes(31)

    # Chain, nonce, priority fee 1, maximum fee 10 gwei, gas 100000, recipient, no value, no input.
    def head(nonce: int) -> list[rlp.Item]:
        fees = [_int_bytes(1), _int_bytes(10**10), _int_bytes(100_000)]
        return [scalar(chain_id), _int_bytes(nonce), *fees, to, b"", b"", []]

    blob, blob_signature = _typed(3, [*head(0), _int_bytes(7), [versioned]])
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
    sender = "0x" + secp256k1.address(KEY).hex()
    (got,) = _serve([blob_object, code_object], [_request("txpool_contentFrom", [sender])])
    pending = got["result"]["pending"]
    # Outside a block the block fields are null and the gas price is the most fee per gas.
    listed = dict.fromkeys(["blockHash", "blockNumber", "blockTimestamp", "transactionIndex"])
    listed |= {"from": sender, "gasPrice": hex(10**10)}
    for nonce, raw, sent in (("0", blob, blob_object), ("1", set_code, code_object)):
        assert pending[nonce] == sent | listed | {"hash": "0x" + keccak256(raw).hex()}


def test_a_pool_transaction_without_a_sender_is_refused() -> None:
    """A pool transaction whose signature names no sender is a bad input, not a node error."""
    bad = _legacy(0) | {"r": "0x0"}
    with raises(rpc.RpcError, "pool: pool transaction: the sender is not recovered") as error:
        _serve([bad], [_request("txpool_status", [])])
    assert error.value.code == 32602
