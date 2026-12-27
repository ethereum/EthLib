"""The payload build, against the first block of a blockchain test at each fork from Paris."""

import pytest

import archives
from ethlib import JsonValue, engine
from ethlib.cryptography.keccak import keccak256
from ethlib.errors import EngineError
from ethlib.execution import blocks
from ethlib.execution.blocks import RecentBlock
from ethlib.serialization import rlp
from ethlib.serialization.rlp import Item
from json_values import as_list as as_list_json, as_object, as_str, load
from parity.runners import genesis_of, pre_state
from raising import raises
from rlp_items import as_bytes, as_int, as_list

from .cases import FORK_OF_NETWORK, config

_BLOCKS = archives.REPO / "tests" / "execution" / "blocks"
GENESES = {
    as_str(case, "network"): as_object(case)
    for case in as_list_json(load(_BLOCKS / "genesis.json"))
}
VECTORS = [as_object(vector) for vector in as_list_json(load(_BLOCKS / "blockchain_tests.json"))]

# The version of engine_forkchoiceUpdated that takes the attributes of each network.
METHODS = {
    "Paris": "engine_forkchoiceUpdatedV1",
    "Shanghai": "engine_forkchoiceUpdatedV2",
    "Cancun": "engine_forkchoiceUpdatedV3",
    "Prague": "engine_forkchoiceUpdatedV3",
    "Osaka": "engine_forkchoiceUpdatedV3",
    "Amsterdam": "engine_forkchoiceUpdatedV4",
}

# The positions of the fields of a header, in its RLP list.
COINBASE, NUMBER, GAS_LIMIT, TIMESTAMP, EXTRA_DATA, MIX_HASH = 2, 8, 9, 11, 12, 13
BLOB_GAS_USED, EXCESS_BLOB_GAS, BEACON_ROOT, SLOT_NUMBER = 17, 18, 19, 22


def _quantity(raw: bytes) -> str:
    """The Engine API quantity of a big-endian number."""
    return hex(int.from_bytes(raw, "big"))


def _data(raw: bytes) -> str:
    """The Engine API data of bytes."""
    return "0x" + raw.hex()


def _first_block(network: str) -> dict[str, JsonValue]:
    """The first block after the genesis of the test that gives the genesis of the network."""
    test = GENESES[network]["test"]
    return next(v for v in VECTORS if v["test"] == test and v["block"] == 0)


def _chain(network: str) -> tuple[dict[str, object], bytes, list[RecentBlock]]:
    """The configuration, the state and the recent blocks of the genesis of a network."""
    genesis = GENESES[network]
    fork = FORK_OF_NETWORK[network]
    block = genesis_of(fork, as_object(genesis, "genesisBlockHeader"), as_object(genesis, "pre"))
    header = rlp.encode(as_list(rlp.decode(block))[0])
    return config(network), pre_state(as_object(genesis, "pre")), [(fork, header, [])]


def _attributes(header: list[Item], withdrawals: list[Item] | None) -> dict[str, object]:
    """The payload attributes that a header and its withdrawals give, at the fork of the header."""
    attributes: dict[str, object] = {
        "timestamp": _quantity(as_bytes(header[TIMESTAMP])),
        "prevRandao": _data(as_bytes(header[MIX_HASH])),
        "suggestedFeeRecipient": _data(as_bytes(header[COINBASE])),
    }
    if withdrawals is not None:
        attributes["withdrawals"] = [
            {
                "index": _quantity(as_bytes(index)),
                "validatorIndex": _quantity(as_bytes(validator)),
                "address": _data(as_bytes(address)),
                "amount": _quantity(as_bytes(amount)),
            }
            for index, validator, address, amount in map(as_list, withdrawals)
        ]
    if len(header) > BEACON_ROOT:
        attributes["parentBeaconBlockRoot"] = _data(as_bytes(header[BEACON_ROOT]))
    if len(header) > SLOT_NUMBER:
        attributes["slotNumber"] = _quantity(as_bytes(header[SLOT_NUMBER]))
        attributes["targetGasLimit"] = _quantity(as_bytes(header[GAS_LIMIT]))
    return attributes


def _payload_transaction(item: Item) -> bytes:
    """A transaction of a block body in the form of an execution payload."""
    # A legacy transaction is its RLP list, and a typed one is already its own bytes.
    return rlp.encode(item) if isinstance(item, list) else item


def _balances(accounts: bytes) -> dict[bytes, int]:
    """The balance of each account of a state in the form of the state root export."""
    entries = map(as_list, as_list(rlp.decode(accounts)))
    return {as_bytes(entry[0]): as_int(entry[2]) for entry in entries}


@pytest.mark.parametrize("network", list(METHODS))
def test_builds_the_block_of_the_fixture(network: str) -> None:
    """The inputs of the first block of a fixture build that block, with the same header hash."""
    vector = _first_block(network)
    items = as_list(rlp.decode(bytes.fromhex(as_str(vector, "rlp").removeprefix("0x"))))
    header, transactions = as_list(items[0]), as_list(items[1])
    withdrawals = as_list(items[3]) if len(items) > 3 else None
    chain_config, state, recent = _chain(network)
    built, accounts, requests, value = engine.build_payload(
        chain_config,
        state,
        recent,
        METHODS[network],
        _attributes(header, withdrawals),
        fee_recipient=as_bytes(header[COINBASE]),
        extra_data=as_bytes(header[EXTRA_DATA]),
        target_gas_limit=as_int(header[GAS_LIMIT]),
        transactions=[_payload_transaction(tx) for tx in transactions],
    )
    built_block = as_list(rlp.decode(built))
    built_header = as_list(built_block[0])
    assert keccak256(rlp.encode(built_header)).hex() == vector["hash"]
    assert built_block[1] == transactions
    # The block passes the state transition, which gives the accounts of the build.
    root, after = blocks.state_transition(
        chain_config, state, recent, recent[0][0], built, check_seal=False
    )
    assert root == built_header[3]
    assert after == accounts
    # The value is what the fee recipient gained: the block pays it only the priority fees.
    coinbase = as_bytes(header[COINBASE])
    gained = _balances(accounts).get(coinbase, 0) - _balances(state).get(coinbase, 0)
    assert value == gained
    # Each of these blocks has a transaction that pays a priority fee, so the value is not 0.
    assert transactions
    assert value > 0
    assert requests == []


# The genesis gas limit of every network, and one step of the header check from it.
GENESIS_GAS_LIMIT = 120_000_000
STEP = GENESIS_GAS_LIMIT // 1024 - 1
SUGGESTED, CHOSEN = bytes([0x66]) * 20, bytes([0x55]) * 20

# Attributes on the genesis of Paris, Cancun and Amsterdam, with a fee recipient to override.
PARIS: dict[str, object] = {
    "timestamp": "0xc",
    "prevRandao": _data(bytes(32)),
    "suggestedFeeRecipient": _data(SUGGESTED),
}
CANCUN = PARIS | {"withdrawals": [], "parentBeaconBlockRoot": _data(bytes(32))}
AMSTERDAM = CANCUN | {"slotNumber": "0x1"}


def _build(
    network: str,
    attributes: dict[str, object],
    *,
    method: str | None = None,
    extra_data: bytes = b"",
    target: int = GENESIS_GAS_LIMIT,
    transactions: list[bytes] | None = None,
    recent: list[RecentBlock] | None = None,
) -> list[Item]:
    """The header that a build gives on the genesis of a network, with no transaction by default."""
    chain_config, state, genesis = _chain(network)
    built, _, _, _ = engine.build_payload(
        chain_config,
        state,
        genesis if recent is None else recent,
        method or METHODS[network],
        attributes,
        fee_recipient=CHOSEN,
        extra_data=extra_data,
        target_gas_limit=target,
        transactions=transactions or [],
    )
    return as_list(rlp.decode(built), 0)


@pytest.mark.parametrize(
    ("target", "gas_limit"),
    [
        pytest.param(GENESIS_GAS_LIMIT * 2, GENESIS_GAS_LIMIT + STEP, id="up"),
        pytest.param(GENESIS_GAS_LIMIT // 2, GENESIS_GAS_LIMIT - STEP, id="down"),
        pytest.param(GENESIS_GAS_LIMIT + 7, GENESIS_GAS_LIMIT + 7, id="within"),
    ],
)
def test_gas_limit_moves_toward_the_target(target: int, gas_limit: int) -> None:
    """Before Amsterdam the gas limit moves toward the builder's target, by one step at most."""
    header = _build("Paris", PARIS, target=target)
    assert as_int(header[GAS_LIMIT]) == gas_limit


def test_target_of_the_attributes_from_amsterdam() -> None:
    """From Amsterdam the target of the attributes counts, and the builder's does not."""
    attributes = AMSTERDAM | {"targetGasLimit": hex(GENESIS_GAS_LIMIT * 2)}
    header = _build("Amsterdam", attributes, target=GENESIS_GAS_LIMIT // 2)
    assert as_int(header[GAS_LIMIT]) == GENESIS_GAS_LIMIT + STEP


def test_builder_chooses_the_fee_recipient() -> None:
    """The coinbase is the fee recipient that the builder chose, not the suggested one."""
    assert _build("Paris", PARIS)[COINBASE] == CHOSEN


@pytest.mark.parametrize("size", [0, 32])
def test_extra_data_up_to_32_bytes(size: int) -> None:
    """Extra data of at most 32 bytes goes into the header as given."""
    assert _build("Paris", PARIS, extra_data=bytes([7]) * size)[EXTRA_DATA] == bytes([7]) * size


def test_extra_data_above_32_bytes() -> None:
    """Extra data of 33 bytes fails the header check, with its block error."""
    with raises(EngineError, "block invalid: extraDataTooLong (size := 33)") as error:
        _build("Paris", PARIS, extra_data=bytes(33))
    assert error.value.code == 208


@pytest.mark.parametrize(
    ("transaction", "message"),
    [
        pytest.param(
            b"",
            "401: transaction 0 does not decode: "
            "EthLib.Execution.Transactions.TransactionError.emptyTransaction",
            id="empty",
        ),
        pytest.param(
            b"\xc1",
            "401: transaction 0 does not decode: "
            "EthLib.Execution.Transactions.TransactionError.decoding "
            "(EthLib.Serialization.Rlp.RlpError.inputTooShort 1 0)",
            id="not-rlp",
        ),
    ],
)
def test_transaction_that_does_not_decode(transaction: bytes, message: str) -> None:
    """A transaction that does not decode at the fork fails with the code of its payload error."""
    with raises(EngineError, message) as error:
        _build("Paris", PARIS, transactions=[transaction])
    assert error.value.code == 401


def test_parent_past_64_bits() -> None:
    """A header number is unbounded, so a parent numbered 2^64 is a head like any other."""
    _, _, recent = _chain("Paris")
    fork, header, ommers = recent[0]
    fields = as_list(rlp.decode(header))
    fields[NUMBER] = (2**64).to_bytes(9, "big")
    built = _build("Paris", PARIS, recent=[(fork, rlp.encode(fields), ommers)])
    assert as_int(built[NUMBER]) == 2**64 + 1


def test_parent_time_past_64_bits() -> None:
    """No 64-bit time of the attributes comes after a parent timed 2^64, so the attributes fail."""
    _, _, recent = _chain("Paris")
    fork, header, ommers = recent[0]
    fields = as_list(rlp.decode(header))
    fields[TIMESTAMP] = (2**64).to_bytes(9, "big")
    with raises(
        EngineError, "engine error: EthLib.Engine.EngineError.invalidPayloadAttributes"
    ) as error:
        _build("Paris", PARIS, recent=[(fork, rlp.encode(fields), ommers)])
    assert error.value.code == 38003


# The target blob gas of Cancun: 3 blobs of 2^17 blob gas each.
CANCUN_TARGET = 3 * 2**17


def _cancun_parent(excess: int, used: int) -> list[RecentBlock]:
    """The genesis of Cancun as a parent with the given excess blob gas and blob gas used."""
    _, _, recent = _chain("Cancun")
    fork, header, ommers = recent[0]
    fields = as_list(rlp.decode(header))
    fields[BLOB_GAS_USED] = used.to_bytes((used.bit_length() + 7) // 8, "big")
    fields[EXCESS_BLOB_GAS] = excess.to_bytes((excess.bit_length() + 7) // 8, "big")
    return [(fork, rlp.encode(fields), ommers)]


def test_excess_blob_gas_past_64_bits() -> None:
    """An excess blob gas of 2^64 or more fails the build, since no header can hold it."""
    # Before Osaka the child's excess is the parent's excess and blob gas minus the target.
    child = 2**64
    with raises(EngineError, f"block invalid: excessBlobGasOverflow (excess := {child})") as error:
        _build("Cancun", CANCUN, recent=_cancun_parent(2**64 - 1, CANCUN_TARGET + 1))
    assert error.value.code == 257


def test_unknown_method() -> None:
    """A method that is not a version of engine_forkchoiceUpdated has code 0."""
    with raises(EngineError, "no method engine_forkchoiceUpdatedV9") as error:
        _build("Paris", PARIS, method="engine_forkchoiceUpdatedV9")
    assert error.value.code == 0


def test_no_recent_block() -> None:
    """A chain without a recent block has no parent to build on, a block error."""
    with raises(EngineError, "block invalid: noParent") as error:
        _build("Paris", PARIS, recent=[])
    assert error.value.code == 226


def test_attributes_not_above_the_parent() -> None:
    """Attributes whose timestamp is not above the parent's are invalid, as for the update."""
    with raises(
        EngineError, "engine error: EthLib.Engine.EngineError.invalidPayloadAttributes"
    ) as error:
        _build("Paris", PARIS | {"timestamp": "0x0"})
    assert error.value.code == 38003


def _request(method: str, params: engine.Params) -> dict[str, object]:
    """A JSON-RPC request of the Engine API."""
    return {"jsonrpc": "2.0", "id": 1, "method": method, "params": params}


def test_node_build_is_valid_from_amsterdam() -> None:
    """At Amsterdam, the node stores its build, returns it with its access list, and imports it."""
    vector = _first_block("Amsterdam")
    header = as_list(rlp.decode(bytes.fromhex(as_str(vector, "rlp").removeprefix("0x"))), 0)
    chain_config, state, recent = _chain("Amsterdam")
    attributes = _attributes(header, [])
    zero = _data(bytes(32))
    head = _data(keccak256(recent[0][1]))
    state_of_head = {"headBlockHash": head, "safeBlockHash": zero, "finalizedBlockHash": zero}
    update = _request(METHODS["Amsterdam"], [state_of_head, attributes])
    (started,) = engine.run_node(chain_config, state, recent[0], [update])
    get = _request("engine_getPayloadV6", [started["response"]["result"]["payloadId"]])
    _, got = engine.run_node(chain_config, state, recent[0], [update, get])
    result = got["response"]["result"]
    payload = result["executionPayload"]
    assert payload["parentHash"] == head
    # The payload carries the access list whose hash its header holds, so its block hash checks.
    params = [payload, [], attributes["parentBeaconBlockRoot"], result["executionRequests"]]
    new = _request("engine_newPayloadV5", params)
    *_, imported = engine.run_node(chain_config, state, recent[0], [update, get, new])
    assert imported["response"] == {
        "result": {
            "status": "VALID",
            "latestValidHash": payload["blockHash"],
            "validationError": None,
        }
    }


def test_testing_build_on_a_block_off_the_canonical_chain() -> None:
    """At Cancun, testing_buildBlockV1 builds on a valid sibling of the head that the node holds."""
    chain_config, state, recent = _chain("Cancun")
    genesis = as_list(rlp.decode(recent[0][1]))
    zero = _data(bytes(32))
    head = _data(keccak256(recent[0][1]))
    time = as_int(genesis[TIMESTAMP])

    def attributes(timestamp: int, recipient: int) -> dict[str, object]:
        # Attributes of version 3 that differ only by the fee recipient, so builds differ.
        return {
            "timestamp": hex(timestamp),
            "prevRandao": zero,
            "suggestedFeeRecipient": _data(recipient.to_bytes(20, "big")),
            "withdrawals": [],
            "parentBeaconBlockRoot": zero,
        }

    def update(block: str, payload_attributes: dict[str, object] | None) -> dict[str, object]:
        state_of_head = {"headBlockHash": block, "safeBlockHash": zero, "finalizedBlockHash": zero}
        return _request(METHODS["Cancun"], [state_of_head, payload_attributes])

    # Two builds on the genesis block give two sibling blocks, one for each fee recipient.
    builds = [update(head, attributes(time + 12, recipient)) for recipient in (1, 2)]
    started = engine.run_node(chain_config, state, recent[0], builds)
    ids = [step["response"]["result"]["payloadId"] for step in started]
    gets = [_request("engine_getPayloadV3", [payload_id]) for payload_id in ids]
    got = engine.run_node(chain_config, state, recent[0], builds + gets)[2:]
    canonical, sibling = (g["response"]["result"]["executionPayload"] for g in got)
    imports = [_request("engine_newPayloadV3", [p, [], zero]) for p in (canonical, sibling)]
    # The head moves to the first block, so its sibling stays valid but off the canonical chain.
    move = update(canonical["blockHash"], None)
    later = attributes(time + 24, 3)
    build = _request("testing_buildBlockV1", [sibling["blockHash"], later, [], None])
    unknown = _request("testing_buildBlockV1", ["0x" + "11" * 32, later, [], None])
    script = builds + gets + imports + [move, build, unknown]
    *_, moved, built, missing = engine.run_node(chain_config, state, recent[0], script)
    assert moved["forkchoice"]["headBlockHash"] == canonical["blockHash"]
    payload = built["response"]["result"]["executionPayload"]
    # The block follows the sibling, with the time and the fee recipient of the request.
    assert payload["parentHash"] == sibling["blockHash"]
    assert payload["blockNumber"] == "0x2"
    assert payload["timestamp"] == hex(time + 24)
    assert payload["feeRecipient"] == later["suggestedFeeRecipient"]
    # The build leaves the head where it was.
    assert built["forkchoice"]["headBlockHash"] == canonical["blockHash"]
    # A parent hash that names no block of the node is an invalid parameter.
    assert str(missing["response"]["error"]["code"]) == "-32602"
