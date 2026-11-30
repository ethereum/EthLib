"""The chain of a network of the engine tests, the vectors they read, and the expected outcome."""

from dataclasses import dataclass
from functools import cache
from pathlib import Path
from typing import Literal, TypeAlias

from ethlib import JsonValue, engine
from json_values import as_bool, as_int, as_list, as_object, as_optional_str, as_str, load

# The network of a fixture, and the case of the Lean fork type that it names.
FORK_OF_NETWORK = {
    "Paris": "paris",
    "Shanghai": "shapella",
    "Cancun": "dencun",
    "Prague": "pectra",
    "Osaka": "fusaka",
    "BPO1": "bpo1",
    "BPO2": "bpo2",
    "Amsterdam": "glamsterdam",
}

# The forks up to Paris, which the fixtures activate at block 0.
BLOCK_FORKS = [
    "frontier",
    "homestead",
    "tangerineWhistle",
    "spuriousDragon",
    "byzantium",
    "constantinople",
    "petersburg",
    "istanbul",
    "berlin",
    "london",
    "paris",
]

# The forks from Shapella, which activate by timestamp.
TIME_FORKS = ["shapella", "dencun", "pectra", "fusaka", "bpo1", "bpo2", "glamsterdam"]

# A transition network runs its second fork from this timestamp on.
TRANSITION_TIME = 15_000

# The fixtures use the deposit contract of mainnet, at the address of EIP-6110.
DEPOSIT_CONTRACT_ADDRESS = bytes.fromhex("00000000219ab540356cbb839cbe05303d7705fa")

# The terminal total difficulty of mainnet, from the configuration section of EIP-3675.
MAINNET_TERMINAL_TOTAL_DIFFICULTY = 58750000000000000000000

# The exceptions that each reason of an invalid payload stands for, by the code of the reason.
EXCEPTIONS = {
    # A transaction does not decode at the fork of the payload.
    401: {
        "BlockException.RLP_STRUCTURES_ENCODING",
        "TransactionException.TYPE_3_TX_PRE_FORK",
        "TransactionException.TYPE_4_TX_PRE_FORK",
        "TransactionException.TYPE_3_TX_CONTRACT_CREATION",
        "TransactionException.TYPE_4_TX_CONTRACT_CREATION",
    },
    # The block hash is not the hash of the header.
    403: {"BlockException.INVALID_BLOCK_HASH"},
    # The expected versioned hashes are not those of the block.
    404: {"BlockException.INVALID_VERSIONED_HASHES"},
    # The block access list is not the RLP form of a block access list.
    406: {"BlockException.INVALID_BLOCK_ACCESS_LIST"},
}


# A fork, whether it activates at a block number or a time, and that number or time.
Activation: TypeAlias = tuple[str, Literal["block", "time"], int]


def activations(network: str) -> list[Activation]:
    """Each fork of a network, such as `CancunToPragueAtTime15k`, with how and when it activates."""
    before, _, after = network.removesuffix("AtTime15k").partition("To")
    first = FORK_OF_NETWORK[before]
    forks: list[Activation] = [(fork, "block", 0) for fork in BLOCK_FORKS]
    if first in TIME_FORKS:
        forks += [(fork, "time", 0) for fork in TIME_FORKS[: TIME_FORKS.index(first) + 1]]
    if after:
        forks.append((FORK_OF_NETWORK[after], "time", TRANSITION_TIME))
    return forks


def _config(forks: list[Activation]) -> dict[str, object]:
    """The chain configuration of the forks, each activation a JSON array as the extension reads."""
    return {
        "chainId": 1,
        "depositContractAddress": DEPOSIT_CONTRACT_ADDRESS,
        "activations": [list(activation) for activation in forks],
    }


def config(network: str) -> dict[str, object]:
    """The chain configuration of a network, such as `CancunToPragueAtTime15k`."""
    return _config(activations(network))


def bogota_config() -> dict[str, object]:
    """The chain of Bogota, the execution side of Hegota, from time 0 on top of Amsterdam."""
    return _config([*activations("Amsterdam"), ("hegota", "time", 0)])


def check(
    network: str, method: str, params: engine.Params, error: str | None, code: str | None
) -> str:
    """Run one payload and assert the outcome that the fixture expects; return its kind."""
    if code is not None:
        # The fixture expects a JSON-RPC error.
        try:
            engine.new_payload(config(network), method, params)
        except engine.EngineError as e:
            assert -e.code == int(code)
            return "error"
        raise AssertionError(f"no error {code}")
    status = engine.new_payload(config(network), method, params)
    assert status["latestValidHash"] is None
    if error is None:
        # A valid payload passes every check before execution.
        assert status["status"] == "SYNCING", status
        return "valid"
    if status["status"] == "SYNCING":
        # The payload fails only when its block runs.
        return "execution"
    reason = int(status["validationError"].split(":")[0])
    assert EXCEPTIONS[reason] & set(error.split("|")), (status, error)
    block_hash = method == "engine_newPayloadV1" and reason == 403
    assert status["status"] == ("INVALID_BLOCK_HASH" if block_hash else "INVALID")
    return "invalid"


# The directory of the engine vectors that the tests read.
_VECTORS = Path(__file__).resolve().parents[4] / "tests" / "engine"


@dataclass(frozen=True, slots=True, kw_only=True)
class Case:
    """One payload of an engine blockchain test, and the outcome that the test expects."""

    file: str
    test: str
    payload: int
    network: str
    method: str
    params: list[JsonValue]
    validation_error: str | None
    error_code: str | None

    @property
    def label(self) -> str:
        """The pytest identifier of the case."""
        return f"{self.network}-{Path(self.file).stem}-{self.test[-50:]}-{self.payload}"


def _case(value: JsonValue) -> Case:
    """The case that one object of `new_payload.json` holds."""
    return Case(
        file=as_str(value, "file"),
        test=as_str(value, "test"),
        payload=as_int(value, "payload"),
        network=as_str(value, "network"),
        method=as_str(value, "method"),
        params=as_list(value, "params"),
        validation_error=as_optional_str(value, "validationError"),
        error_code=as_optional_str(value, "errorCode"),
    )


@cache
def new_payload_cases() -> tuple[Case, ...]:
    """The engine_newPayload requests of `new_payload.json`, each with its expected outcome."""
    return tuple(_case(value) for value in as_list(load(_VECTORS / "new_payload.json")))


@dataclass(frozen=True, slots=True, kw_only=True)
class Payload:
    """One payload of a chain, and the version of the update that makes it the head."""

    block_hash: str
    parent_hash: str
    number: str
    timestamp: str
    valid: bool
    forkchoice_updated_version: str


@dataclass(frozen=True, slots=True, kw_only=True)
class Chain:
    """The genesis, the payloads and the last block of a chain of an engine blockchain test."""

    file: str
    test: str
    network: str
    genesis_hash: str
    genesis_number: str
    genesis_timestamp: str
    payloads: list[Payload]
    lastblockhash: str

    @property
    def label(self) -> str:
        """The pytest identifier of the chain."""
        return f"{self.network}-{self.test[-60:]}"


def _payload(value: JsonValue) -> Payload:
    """The payload that one object of a chain holds."""
    return Payload(
        block_hash=as_str(value, "blockHash"),
        parent_hash=as_str(value, "parentHash"),
        number=as_str(value, "number"),
        timestamp=as_str(value, "timestamp"),
        valid=as_bool(value, "valid"),
        forkchoice_updated_version=as_str(value, "forkchoiceUpdatedVersion"),
    )


def _chain(value: JsonValue) -> Chain:
    """The chain that one object of `forkchoice.json` holds."""
    return Chain(
        file=as_str(value, "file"),
        test=as_str(value, "test"),
        network=as_str(value, "network"),
        genesis_hash=as_str(value, "genesisHash"),
        genesis_number=as_str(value, "genesisNumber"),
        genesis_timestamp=as_str(value, "genesisTimestamp"),
        payloads=[_payload(payload) for payload in as_list(value, "payloads")],
        lastblockhash=as_str(value, "lastblockhash"),
    )


@cache
def forkchoice_chains() -> tuple[Chain, ...]:
    """The chains of `forkchoice.json`, each with the payloads that become its head."""
    return tuple(_chain(value) for value in as_list(load(_VECTORS / "forkchoice.json")))


@dataclass(frozen=True, slots=True, kw_only=True)
class Example:
    """One example of the OpenRPC specification: a request and its result."""

    file: str
    example: str
    method: str
    params: list[JsonValue]
    result: JsonValue

    @property
    def label(self) -> str:
        """The pytest identifier of the example."""
        return self.example.replace(" ", "-")


def _example(value: JsonValue) -> Example:
    """The example that one object of `openrpc.json` holds."""
    return Example(
        file=as_str(value, "file"),
        example=as_str(value, "example"),
        method=as_str(value, "method"),
        params=as_list(value, "params"),
        result=as_object(value)["result"],
    )


@cache
def openrpc_examples() -> tuple[Example, ...]:
    """The request examples of `openrpc.json`, each with its result."""
    return tuple(_example(value) for value in as_list(load(_VECTORS / "openrpc.json")))
