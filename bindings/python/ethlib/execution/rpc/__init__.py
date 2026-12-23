"""The execution JSON-RPC API: its parameter readers, error codes, and a chain that serves it."""

from collections.abc import Collection, Sequence
from dataclasses import dataclass
from typing import Any, Literal, TypeAlias, overload

# Every domain links into one extension module.
# That module lives in the `cryptography` package.
from ethlib.cryptography import _native
from ethlib.errors import RpcError
from ethlib.execution.rpc._types import (
    BlockParam,
    BlockTag,
    SignedCode as _SignedCode,
)

# The schemas of the source whose values read as an `int`.
NumberSchema: TypeAlias = Literal["byte", "uint", "uint32", "uint64", "uint256", "uintDecimal"]

# The schemas of the source whose values read as `bytes`.
# A storage slot of type `bytesMax32` reads as its 32 bytes.
BytesSchema: TypeAlias = Literal[
    "bytes",
    "bytesMax32",
    "bytes4",
    "bytes8",
    "bytes16",
    "bytes32",
    "bytes48",
    "bytes65",
    "bytes96",
    "bytes256",
    "hash32",
    "address",
]

# The schemas of the source of a block parameter.
BlockSchema: TypeAlias = Literal[
    "BlockNumberOrTag", "BlockNumberOrTagForRange", "BlockNumberOrTagOrHash"
]

# Every schema that the reader knows.
Schema: TypeAlias = NumberSchema | BytesSchema | BlockSchema


@dataclass(frozen=True, slots=True, kw_only=True)
class ErrorCode:
    """An error code of the execution JSON-RPC API, with the message that its group gives it."""

    code: int
    message: str


@dataclass(frozen=True, slots=True, kw_only=True)
class ErrorGroup:
    """A group of error codes, with the least and the greatest code it declares, if any."""

    name: str
    range: tuple[int, int] | None
    errors: tuple[ErrorCode, ...]


@overload
def read_param(schema: NumberSchema, value: object) -> int: ...
@overload
def read_param(schema: BytesSchema, value: object) -> bytes: ...
@overload
def read_param(schema: BlockSchema, value: object) -> BlockParam: ...
@overload
def read_param(schema: Schema, value: object) -> int | bytes | BlockParam: ...
def read_param(schema: Schema, value: object) -> int | bytes | BlockParam:
    """
    Read the JSON value of a parameter, as `json.loads` gives it, under a schema of the API.

    A value that the schema rejects raises RpcError with code 32602, and the reason as message.
    An unknown schema raises RpcError with code 0.
    """
    return _native.rpc_read_param(schema, value)


def _code(signed: _SignedCode) -> int:
    negative, magnitude = signed
    return -magnitude if negative else magnitude


def _error_code(entry: tuple[_SignedCode, str]) -> ErrorCode:
    code, message = entry
    return ErrorCode(code=_code(code), message=message)


def error_groups() -> tuple[ErrorGroup, ...]:
    """The groups of error codes of the execution JSON-RPC API, in the order of the source."""
    # The two groups of JSON-RPC itself declare no range.
    return tuple(
        ErrorGroup(
            name=name,
            range=None if bounds is None else (_code(bounds[0]), _code(bounds[1])),
            errors=tuple(_error_code(entry) for entry in errors),
        )
        for name, bounds, errors in _native.rpc_error_groups()
    )


def pruned_history_unavailable() -> ErrorCode:
    """The code of history that the node pruned, which many methods list outside every group."""
    return _error_code(_native.rpc_pruned_history_unavailable())


# A block of a chain: the name of its fork, then its RLP form.
ChainBlock: TypeAlias = tuple[str, bytes]


def serve(
    config: dict[str, Any],
    state: bytes,
    blocks: Sequence[ChainBlock],
    forkchoice: tuple[bytes, bytes, bytes],
    network_id: int,
    requests: list[str] | tuple[str, ...],
    *,
    check_seal: bool = True,
    pruned_access_lists: Collection[int] = (),
) -> list[str | None]:
    """
    Answer the texts of JSON-RPC requests from a chain, with the text of each response.

    A notification, or a batch of notifications, gets None.

    The chain is its configuration, the state of its first block, and its blocks in order.
    Each later block runs through the state transition, which checks the seal if check_seal is set.
    The forkchoice is the head, safe and finalized hashes; a zero safe or finalized hash names none.
    A block that does not decode or fails its transition raises RpcError with its block error code.
    Any other bad input raises RpcError with code 0, such as a head that is not the last block.

    eth_config reports configurations from Dencun through Hegotá.
    If only one supported fork time follows the head, next and last show the same configuration.
    If none remains, both fields are null in the JSON response.
    At Hegotá, systemContracts includes the validator and builder registration addresses.

    For eth_config, config may give mergeForkBlock, the FORK_NEXT_VALUE of EIP-3675.
    When the first block is not block zero, eth_config needs genesisHash and genesisTime in config.
    When it is block zero, serve reads both from it, and any given values must match.
    A malformed, partial or mismatched value of these keys raises RpcError with code 0.

    pruned_access_lists names block numbers whose block access lists the node pruned.
    From Glamsterdam, both access-list methods answer code 4444 for a block with such a number.
    """
    view = (config, state, list(blocks), forkchoice, network_id, check_seal)
    return _native.rpc_serve(view, list(pruned_access_lists), requests)


def serve_testing(
    config: dict[str, Any],
    state: bytes,
    blocks: Sequence[ChainBlock],
    forkchoice: tuple[bytes, bytes, bytes],
    network_id: int,
    requests: list[str] | tuple[str, ...],
    *,
    check_seal: bool = True,
    pruned_access_lists: Collection[int] = (),
) -> list[str | None]:
    """
    Answer requests from a chain as serve does, with the testing methods.

    Each request sees the chain that the requests before it left, so a commit moves the head.
    """
    view = (config, state, list(blocks), forkchoice, network_id, check_seal)
    return _native.rpc_serve_testing(view, list(pruned_access_lists), requests)


def serve_pool(
    config: dict[str, Any],
    state: bytes,
    blocks: Sequence[ChainBlock],
    forkchoice: tuple[bytes, bytes, bytes],
    network_id: int,
    pool: Sequence[str],
    requests: list[str] | tuple[str, ...],
    *,
    check_seal: bool = True,
) -> list[str | None]:
    """
    Answer the texts of JSON-RPC requests as serve does, with the txpool methods over a pool.

    eth_getTransactionByHash also finds a transaction of the pool that no canonical block includes.
    Each entry of pool is the JSON text of a signed transaction object, in the order of the pool.
    The chain and the errors are those of serve, without pruned access lists.
    A pool entry that does not read, or has no sender or no hash, raises RpcError with code 32602.
    """
    view = (config, state, list(blocks), forkchoice, network_id, check_seal)
    return _native.rpc_serve_pool(view, list(pool), requests)


@dataclass(frozen=True, slots=True)
class FilterStep:
    """A step of a node that keeps filters: its chain, the pool arrivals in order, its requests."""

    blocks: Sequence[ChainBlock]
    forkchoice: tuple[bytes, bytes, bytes]
    arrivals: Sequence[bytes]
    requests: Sequence[str]


def serve_filters(
    config: dict[str, Any],
    state: bytes,
    network_id: int,
    steps: Sequence[FilterStep],
    *,
    check_seal: bool = True,
) -> list[list[str | None]]:
    """
    Answer the requests of each step from a node that keeps filters, as serve does for one chain.

    The filters start empty, and each request sees those that the requests before it left.
    Each step builds its chain from config, state and its blocks, as serve does.
    The arrivals of a step must extend those of the step before it.
    """
    return _native.rpc_serve_filters(
        [
            (
                (config, state, list(step.blocks), step.forkchoice, network_id, check_seal),
                list(step.arrivals),
                list(step.requests),
            )
            for step in steps
        ]
    )


@dataclass(frozen=True, slots=True)
class SubscriptionStep:
    """A step of a node with subscriptions: its chain, its pool arrivals as texts, its requests."""

    blocks: Sequence[ChainBlock]
    forkchoice: tuple[bytes, bytes, bytes]
    arrivals: Sequence[str]
    requests: Sequence[str]


def serve_subscriptions(
    config: dict[str, Any],
    state: bytes,
    network_id: int,
    steps: Sequence[SubscriptionStep],
    *,
    check_seal: bool = True,
) -> list[tuple[list[str], list[str | None]]]:
    """
    Answer the requests of each step from a node with subscriptions, after its notifications.

    A step first notifies the changes since the step before, so the first step notifies nothing.
    A request without an id, or a batch of only such requests, gets None.
    The subscriptions start empty, and each request sees those that the requests before it left.
    Each step builds its chain from config, state and its blocks, as serve does.
    An arrival is the JSON text of a signed transaction object.
    Arrivals that do not extend those of the step before raise RpcError with code 32602.
    An arrival that does not read, or has no sender or no hash, raises RpcError with code 32602.
    A subscription whose notifications fail makes the call raise RpcError.
    """
    return _native.rpc_serve_subscriptions(
        [
            (
                (config, state, list(step.blocks), step.forkchoice, network_id, check_seal),
                list(step.arrivals),
                list(step.requests),
            )
            for step in steps
        ]
    )


def encode_block_access_list(value: object) -> bytes:
    """
    Encode a block access-list JSON value as its EIP-7928 RLP bytes.

    The value is the JSON result of eth_getBlockAccessList, as json.loads gives it.
    A value outside the schema raises RpcError with code 32602, and the reason as message.
    An encoding failure raises RpcError with code 32603.
    """
    return _native.rpc_encode_block_access_list(value)


def apply_overrides(state: bytes, overrides: object) -> bytes:
    """
    The state root after the account overrides of one block of eth_simulateV1.

    The state is in the input form of state_root.
    The overrides are the JSON object stateOverrides.
    Moves of precompiles are not checked, and change no state.
    An object outside its schema raises RpcError with code 32602, and the reason as message.
    A state that does not decode raises RpcError with the code of its state error.
    """
    return _native.rpc_apply_overrides(state, overrides)


__all__ = [
    "BlockParam",
    "BlockSchema",
    "BlockTag",
    "BytesSchema",
    "ChainBlock",
    "ErrorCode",
    "ErrorGroup",
    "FilterStep",
    "NumberSchema",
    "RpcError",
    "Schema",
    "SubscriptionStep",
    "apply_overrides",
    "encode_block_access_list",
    "error_groups",
    "pruned_history_unavailable",
    "read_param",
    "serve",
    "serve_filters",
    "serve_pool",
    "serve_subscriptions",
    "serve_testing",
]
