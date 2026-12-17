"""The test chain of ethereum/execution-apis, and the exchanges of its `.io` fixtures."""

import json
from collections.abc import Iterable, Iterator, Mapping
from dataclasses import dataclass
from functools import cache
from pathlib import Path
from typing import Any, Final

from ethlib.chain import active_fork
from ethlib.cryptography import secp256k1
from ethlib.cryptography.keccak import keccak256
from ethlib.execution import blocks, rpc
from ethlib.serialization import rlp
from ethlib.serialization.rlp import Item
from json_values import as_object, parse
from rlp_items import as_int, as_list

# `fixtures/README.md` gives the origin of the files and their licence.
FIXTURES: Final = Path(__file__).resolve().parent / "fixtures"

# Each fork of the genesis configuration, by its key, with the name of its EthLib fork.
# The key `eip158Block` is left out: it equals `eip155Block`, and both start Spurious Dragon.
# The chain merges at block 36, where its terminal total difficulty of 4732480 is reached.
GENESIS_FORKS: Final = {
    "homesteadBlock": "homestead",
    "eip150Block": "tangerineWhistle",
    "eip155Block": "spuriousDragon",
    "byzantiumBlock": "byzantium",
    "constantinopleBlock": "constantinople",
    "petersburgBlock": "petersburg",
    "istanbulBlock": "istanbul",
    "muirGlacierBlock": "muirGlacier",
    "berlinBlock": "berlin",
    "londonBlock": "london",
    "arrowGlacierBlock": "arrowGlacier",
    "grayGlacierBlock": "grayGlacier",
    "mergeNetsplitBlock": "paris",
    "shanghaiTime": "shapella",
    "cancunTime": "dencun",
    "pragueTime": "pectra",
    "osakaTime": "fusaka",
    "bpo1Time": "bpo1",
    "bpo2Time": "bpo2",
    "amsterdamTime": "glamsterdam",
}

# The keys of the configuration that hold no fork activation.
OTHER_KEYS: Final = {
    "chainId",
    "eip158Block",
    "terminalTotalDifficulty",
    "depositContractAddress",
    "ethash",
    "blobSchedule",
}


def scalar(value: str | int) -> bytes:
    """The shortest big-endian bytes of a nonnegative integer or hexadecimal quantity."""
    number = int(value, 16) if isinstance(value, str) else value
    return number.to_bytes((number.bit_length() + 7) // 8, "big")


# A key whose account does not exist on the test chain, so its next nonce is 0.
POOL_KEY: Final = bytes(31) + b"\x07"


def pool_transfer(nonce: int, value: int = 0) -> tuple[dict[str, Any], str]:
    """A signed legacy transfer of POOL_KEY with no chain id: its object and its hash."""
    to = bytes(19) + b"\x01"
    fields = [scalar(nonce), scalar(10**9), scalar(21_000), to, scalar(value), b""]
    signature = secp256k1.sign(POOL_KEY, keccak256(rlp.encode(fields)))
    r, s, v = signature[:32], signature[32:64], signature[64]
    signed = fields + [scalar(27 + v), r.lstrip(b"\0"), s.lstrip(b"\0")]
    tx = {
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
    return tx, "0x" + keccak256(rlp.encode(signed)).hex()


def _hex(value: str) -> bytes:
    return bytes.fromhex(value.removeprefix("0x"))


def chain_config(config: Mapping[str, Any]) -> dict[str, Any]:
    """The chain configuration of a genesis file, in the form that the exports read."""
    assert set(config) == set(GENESIS_FORKS) | OTHER_KEYS
    assert config["eip158Block"] == config["eip155Block"]
    activations = [["frontier", "block", 0]] + [
        [fork, "block" if key.endswith("Block") else "time", config[key]]
        for key, fork in GENESIS_FORKS.items()
    ]
    # Each blob schedule starts at the time of the fork whose name it carries.
    blob_schedules = [
        ["time", config[f"{name}Time"], s["target"], s["max"], s["baseFeeUpdateFraction"]]
        for name, s in config["blobSchedule"].items()
    ]
    return {
        "chainId": config["chainId"],
        "depositContractAddress": config["depositContractAddress"],
        "activations": activations,
        "blobSchedules": blob_schedules,
        # The FORK_NEXT_VALUE of EIP-3675; without it, the fork ID would omit the Merge.
        "mergeForkBlock": config["mergeNetsplitBlock"],
    }


def genesis_state(alloc: Mapping[str, Mapping[str, Any]]) -> bytes:
    """The state of a genesis file, in the form of the state root export."""
    return rlp.encode(
        [
            [
                _hex(address),
                scalar(account.get("nonce", 0)),
                scalar(account.get("balance", 0)),
                _hex(account.get("code", "0x")),
                [
                    [_hex(key).rjust(32, b"\0"), scalar(value)]
                    for key, value in account.get("storage", {}).items()
                ],
            ]
            for address, account in alloc.items()
        ]
    )


def rlp_items(data: bytes) -> Iterator[bytes]:
    """The RLP lists that a byte string holds one after the other."""
    start = 0
    while start < len(data):
        prefix = data[start]
        assert prefix >= 0xC0, "a block is an RLP list"
        if prefix <= 0xF7:
            end = start + 1 + prefix - 0xC0
        else:
            width = prefix - 0xF7
            end = start + 1 + width + int.from_bytes(data[start + 1 : start + 1 + width], "big")
        yield data[start:end]
        start = end


@dataclass(frozen=True, slots=True, kw_only=True)
class ReplayChain:
    """The test chain: its configuration, genesis state, blocks, forkchoice and network ID."""

    config: dict[str, Any]
    state: bytes
    blocks: tuple[rpc.ChainBlock, ...]
    forkchoice: tuple[bytes, bytes, bytes]
    network_id: int

    def serve(self, requests: list[str]) -> list[str | None]:
        """The texts of the responses of the chain to the texts of requests."""
        return rpc.serve(
            self.config,
            self.state,
            self.blocks,
            self.forkchoice,
            self.network_id,
            requests,
            check_seal=False,
        )


def _fork_of(config: dict[str, Any], header: list[Item]) -> str:
    number = as_int(header[8])
    timestamp = as_int(header[11])
    fork = active_fork(config, number, timestamp)
    assert fork is not None
    return fork


def synthetic_genesis(fork: str, state: bytes) -> bytes:
    """An empty genesis block of a fork at time 100."""
    return blocks.genesis_block(
        fork,
        state,
        timestamp=100,
        coinbase=bytes(20),
        difficulty=0,
        gas_limit=30000000,
        extra_data=b"",
        mix_hash=bytes(32),
        nonce=bytes(8),
    )


def genesis_block(config: dict[str, Any], coinbase: bytes | None = None) -> rpc.ChainBlock:
    """The genesis block of the fixtures, with its own fee recipient unless `coinbase` is given."""
    genesis = json.loads((FIXTURES / "genesis.json").read_text())
    fork = active_fork(config, int(genesis["number"], 16), int(genesis["timestamp"], 16))
    assert fork is not None
    # The fee recipient of the file is replaced when the caller gives one.
    if coinbase is not None:
        genesis["coinbase"] = "0x" + coinbase.hex()
    block = blocks.genesis_block_of_file(fork, genesis)
    return fork, block


@cache
def replay_chain() -> ReplayChain:
    """The chain of the fixtures, from genesis to the head of its forkchoice update."""
    genesis = json.loads((FIXTURES / "genesis.json").read_text())
    config = chain_config(genesis["config"])
    state = genesis_state(genesis["alloc"])
    chain: list[rpc.ChainBlock] = [genesis_block(config)]
    for raw in rlp_items((FIXTURES / "chain.rlp").read_bytes()):
        chain.append((_fork_of(config, as_list(rlp.decode(raw), 0)), raw))
    # The forkchoice update of the fixtures names the head, safe and finalized blocks.
    update = json.loads((FIXTURES / "headfcu.json").read_text())
    names = update["params"][0]
    forkchoice = (
        _hex(names["headBlockHash"]),
        _hex(names["safeBlockHash"]),
        _hex(names["finalizedBlockHash"]),
    )
    environment = json.loads((FIXTURES / "forkenv.json").read_text())
    return ReplayChain(
        config=config,
        state=state,
        blocks=tuple(chain),
        forkchoice=forkchoice,
        network_id=int(environment["HIVE_NETWORK_ID"]),
    )


def block_hash(block: rpc.ChainBlock) -> bytes:
    """The hash of the header of a block of the chain."""
    _, raw = block
    return keccak256(rlp.encode(as_list(rlp.decode(raw))[0]))


@dataclass(frozen=True, slots=True, kw_only=True)
class Exchange:
    """One request of a fixture and the response that it expects."""

    request: str
    response: dict[str, Any]


@dataclass(frozen=True, slots=True, kw_only=True)
class Fixture:
    """A `.io` fixture: its method, its exchanges, and whether it checks the schema only."""

    method: str
    exchanges: tuple[Exchange, ...]
    speconly: bool


def read_fixture(path: Path) -> Fixture:
    """The exchanges of a `.io` file, without its comments and its validation script."""
    lines = path.read_text().splitlines()
    if "--" in lines:
        lines = lines[: lines.index("--")]
    speconly = any(line.startswith("// speconly:") for line in lines)
    requests = [line[3:] for line in lines if line.startswith(">> ")]
    responses = [json.loads(line[3:]) for line in lines if line.startswith("<< ")]
    assert len(requests) == len(responses), path
    exchanges = tuple(
        Exchange(request=request, response=response)
        for request, response in zip(requests, responses, strict=True)
    )
    return Fixture(method=path.parent.name, exchanges=exchanges, speconly=speconly)


def request_text(method: str, params: list[object]) -> str:
    """The text of a request with the id 1."""
    return json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params})


def answers_of(texts: Iterable[str]) -> dict[str, dict[str, Any]]:
    """The response of the chain to each request, by its text."""
    # Each call of `serve` replays the whole chain, then answers each request on its own.
    # So one call answers every request, whatever the order or the duplicates.
    requests = sorted(set(texts))
    responses = replay_chain().serve(requests)
    answers: dict[str, dict[str, Any]] = {}
    for request, text in zip(requests, responses, strict=True):
        assert text is not None, request
        answers[request] = as_object(parse(text))
    return answers


def fixture_requests(paths: Iterable[Path]) -> list[str]:
    """The text of each request of the fixtures."""
    return [exchange.request for path in paths for exchange in read_fixture(path).exchanges]


def fixture_answers(paths: Iterable[Path]) -> dict[str, dict[str, Any]]:
    """The response of the chain to each request of the fixtures, by its text."""
    return answers_of(fixture_requests(paths))


def with_detail(error: Mapping[str, Any], detail: str) -> dict[str, Any]:
    """The error object of a code with a detail, which goes in its message and never in its data."""
    return {"code": error["code"], "message": f"{error['message']}: {detail}"}


# The fields of a CallFrame and of a CallLog in `call-tracer.yaml` of the source.
_FRAME_REQUIRED: Final = frozenset({"type", "from", "gas", "gasUsed", "input"})
_FRAME_OPTIONAL: Final = frozenset(
    {"to", "value", "output", "error", "revertReason", "calls", "logs"}
)
_FRAME_TYPES: Final = frozenset(
    {"CALL", "CALLCODE", "DELEGATECALL", "STATICCALL", "CREATE", "CREATE2", "SELFDESTRUCT"}
)
_LOG_FIELDS: Final = frozenset({"address", "topics", "data", "position", "index"})


def check_call_frame(frame: object) -> None:
    """Raise unless the frame fits the CallFrame schema of the source, with its frames."""
    if not isinstance(frame, dict):
        raise ValueError("frame: not an object")
    if not _FRAME_REQUIRED <= set(frame) <= _FRAME_REQUIRED | _FRAME_OPTIONAL:
        raise ValueError("frame: lacks a required field or has an unknown one")
    if frame["type"] not in _FRAME_TYPES:
        raise ValueError("type: not an opcode of the schema")
    for name in ("from", "to"):
        if name in frame:
            rpc.read_param("address", frame[name])
    for name in ("gas", "gasUsed"):
        rpc.read_param("uint", frame[name])
    if "value" in frame:
        rpc.read_param("uint256", frame["value"])
    for name in ("input", "output"):
        if name in frame:
            rpc.read_param("bytes", frame[name])
    # The source omits an empty output, an empty list and an absent error, never as null.
    if frame.get("output") == "0x" or frame.get("calls") == [] or frame.get("logs") == []:
        raise ValueError("frame: an empty field that the source omits")
    for name in ("error", "revertReason"):
        if name in frame and (not isinstance(frame[name], str) or not frame[name]):
            raise ValueError(f"{name}: not a non-empty string")
    if "revertReason" in frame and frame.get("error") != "execution reverted":
        raise ValueError("revertReason: on a frame that did not revert")
    # Only STATICCALL has no value, and only a creation that failed has no recipient.
    if ("value" in frame) == (frame["type"] == "STATICCALL"):
        raise ValueError("value: present on STATICCALL, or absent on another frame")
    if "to" not in frame and not (frame["type"] in {"CREATE", "CREATE2"} and "error" in frame):
        raise ValueError("to: absent on a frame that is not a failed creation")
    if frame["type"] == "SELFDESTRUCT" and (frame["gas"], frame["gasUsed"]) != ("0x0", "0x0"):
        raise ValueError("SELFDESTRUCT: gas or gasUsed not 0x0")
    # The logs of a failed frame never take effect.
    if "logs" in frame and "error" in frame:
        raise ValueError("logs: on a frame that failed")
    for name in ("calls", "logs"):
        if not isinstance(frame.get(name, []), list):
            raise ValueError(f"{name}: not an array")
    for log in frame.get("logs", []):
        if not isinstance(log, dict) or set(log) != _LOG_FIELDS:
            raise ValueError("logs: an entry is not a CallLog")
        rpc.read_param("address", log["address"])
        if not isinstance(log["topics"], list):
            raise ValueError("topics: not an array")
        for topic in log["topics"]:
            rpc.read_param("bytes32", topic)
        rpc.read_param("bytes", log["data"])
        rpc.read_param("uint", log["position"])
        rpc.read_param("uint", log["index"])
    for child in frame.get("calls", []):
        check_call_frame(child)
