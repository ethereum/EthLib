"""The Engine API between the consensus and the execution layers."""

from collections.abc import Sequence
from typing import Any, TypeAlias

# Every domain links into one extension module.
# That module lives in the `cryptography` package.
from ethlib.consensus import ForkChoiceStep
from ethlib.cryptography import _native
from ethlib.engine._types import (
    ForkchoiceStatusName,
    PayloadStatusName,
)
from ethlib.errors import EngineError, JwtError, ProposerError
from ethlib.execution.blocks import RecentBlock

# The parameters of a request: a JSON array, as `json.loads` gives it, or a tuple.
# Its items are `Any`, as for `json.dumps`, since `list` is invariant in its items.
# So a list of `JsonValue` would reject a caller's `list[str]`.
Params: TypeAlias = list[Any] | tuple[Any, ...]


def jwt_build(secret: bytes, issued_at: int) -> str:
    """Build an HS256 Engine token from a 32-byte secret and an issued-at time in seconds."""
    return _native.engine_jwt_build(secret, issued_at)


def jwt_check(secret: bytes, token: str, clock: int) -> bool:
    """Accept an HS256 Engine token only within 60 seconds of its issued-at time."""
    return _native.engine_jwt_check(secret, token, clock)


def new_payload(config: dict[str, Any], method: str, params: Params) -> dict[str, Any]:
    """The payload status of an `engine_newPayload` call, without the state of the parent."""
    request = {"jsonrpc": "2.0", "id": 1, "method": method, "params": params}
    return _native.engine_new_payload(config, request)


def new_payload_on_chain(
    config: dict[str, Any],
    state: bytes,
    recent: Sequence[RecentBlock],
    method: str,
    params: Params,
    *,
    terminal_total_difficulty: int,
    total_difficulty: int,
) -> tuple[dict[str, Any], bytes, bytes] | tuple[dict[str, Any], None, None]:
    """The payload status of an `engine_newPayload` call, on a chain that holds the parent."""
    # `total_difficulty` is that of the last recent block.
    # A last block before Paris must be terminal for `terminal_total_difficulty`.
    # A valid payload also gives the RLP encodings of its header and of the accounts after it.
    request = {"jsonrpc": "2.0", "id": 1, "method": method, "params": params}
    items = [(name, header, list(ommers)) for name, header, ommers in recent]
    return _native.engine_new_payload_on_chain(
        config, state, items, terminal_total_difficulty, total_difficulty, request
    )


def new_payload_routes(
    config: dict[str, Any], preset: str, fork: str, request: bytes
) -> tuple[list[Any] | None, str | None, int | None, bool]:
    """Run a beacon payload request in SSZ through the JSON method and the beacon engine."""
    # The result is the JSON parameters, then the status of the method or the code of its error.
    # Last comes whether the beacon engine accepts, with the state transition taken as passed.
    # Neither route holds the parent's state, so both stop before execution.
    # The parameters are None only for a preset whose logs Bloom filter is not 256 bytes.
    return _native.engine_new_payload_routes(config, preset, fork, request)


def build_payload(
    config: dict[str, Any],
    state: bytes,
    recent: Sequence[RecentBlock],
    method: str,
    attributes: dict[str, Any],
    *,
    fee_recipient: bytes,
    extra_data: bytes,
    target_gas_limit: int,
    transactions: Sequence[bytes],
) -> tuple[bytes, bytes, list[bytes], int]:
    """The block that payload attributes build on a chain, its accounts, requests and value."""
    # The attributes pass the checks of the forkchoice update `method` against the last block.
    items = [(name, header, list(ommers)) for name, header, ommers in recent]
    return _native.engine_build_payload(
        config,
        state,
        items,
        method,
        attributes,
        fee_recipient,
        extra_data,
        target_gas_limit,
        list(transactions),
    )


def forkchoice_updated(
    config: dict[str, Any],
    tree: Sequence[dict[str, Any]],
    method: str,
    params: Params,
    finalized: str | None = None,
    *,
    terminal_total_difficulty: int,
) -> dict[str, Any]:
    """The response to an `engine_forkchoiceUpdated` call, against a tree of known blocks."""
    # Each block of the tree has a block hash, a parent hash, a validity, a number and a time.
    # A block of proof of work also has `totalDifficulty` and `parentTotalDifficulty`.
    # The most recent one on the chain of the head must be terminal for `terminal_total_difficulty`.
    # The execution layer may know a finalized block, the latest one an earlier update named.
    request = {"jsonrpc": "2.0", "id": 1, "method": method, "params": params}
    return _native.engine_forkchoice_updated(
        config, list(tree), finalized, terminal_total_difficulty, request
    )


# One entry of a blob pool: the versioned hash, the blob, the blob proof, and the 128 cells.
# Each item of the cells is a cell and its proof, or None where the pool lacks it.
# None in place of the cells means that the pool holds no cell of the blob.
# A pool holds each versioned hash once, and takes requests of at least 128 hashes.
PoolEntry: TypeAlias = tuple[
    bytes, bytes | None, bytes | None, Sequence[tuple[bytes, bytes] | None] | None
]


def get_blobs(
    pool: Sequence[PoolEntry],
    fork: str,
    method: str,
    params: Params,
    *,
    serving: bool = True,
    max_request: int = 128,
) -> list[dict[str, Any] | None] | None:
    """The answer to an `engine_getBlobs` call, from a blob pool at the active fork of the node."""
    request = {"jsonrpc": "2.0", "id": 1, "method": method, "params": params}
    entries = [
        (versioned_hash, blob, proof, None if cells is None else list(cells))
        for versioned_hash, blob, proof, cells in pool
    ]
    return _native.engine_get_blobs(entries, serving, max_request, fork, request)


# One withdrawal of a body: the index, the validator index, the 20-byte address and the amount.
WithdrawalEntry: TypeAlias = tuple[int, int, bytes, int]

# One block of a store of bodies: the block hash, its number if canonical, and its fork.
# Then come its transactions, its withdrawals (None before Shapella) and its block access list.
# The access list is None before Glamsterdam, and from Glamsterdam when the node pruned it.
# A store holds each hash once, one canonical block per number, and one at the latest number.
BodyEntry: TypeAlias = tuple[
    bytes, int | None, str, Sequence[bytes], Sequence[WithdrawalEntry] | None, bytes | None
]


def get_payload_bodies(
    store: Sequence[BodyEntry],
    latest: int,
    method: str,
    params: Params,
    *,
    max_request: int = 32,
) -> list[dict[str, Any] | None]:
    """The answer to an `engine_getPayloadBodiesByHash` or `ByRange` call, from a store."""
    request = {"jsonrpc": "2.0", "id": 1, "method": method, "params": params}
    entries = [
        (
            block_hash,
            number,
            fork,
            list(transactions),
            None if withdrawals is None else list(withdrawals),
            access_list,
        )
        for block_hash, number, fork, transactions, withdrawals, access_list in store
    ]
    return _native.engine_get_payload_bodies(entries, latest, max_request, request)


# One completed build: the 8-byte payload ID, its fork, then the four results of build_payload.
# They are the block in RLP form, the accounts after it, the requests and the value in wei.
# Then come the network forms of the block's blob transactions, in block order.
# Then comes the shouldOverrideBuilder flag, and last the block access list.
# The access list is None before Amsterdam, and from it the list whose hash the header holds.
# A store holds each payload ID once.
PayloadEntry: TypeAlias = tuple[
    bytes, str, bytes, bytes, Sequence[bytes], int, Sequence[bytes], bool, bytes | None
]


def get_payload(
    config: dict[str, Any], store: Sequence[PayloadEntry], method: str, params: Params
) -> dict[str, Any]:
    """The answer to an `engine_getPayload` call, from a snapshot of completed builds."""
    request = {"jsonrpc": "2.0", "id": 1, "method": method, "params": params}
    entries = [
        (
            identifier,
            fork,
            block,
            accounts,
            list(requests),
            value,
            list(network),
            override,
            access_list,
        )
        for identifier, fork, block, accounts, requests, value, network, override, access_list in (
            store
        )
    ]
    return _native.engine_get_payload(config, entries, request)


def read_payload_status(
    status: dict[str, Any],
) -> tuple[PayloadStatusName, bytes | None, str | None]:
    """The status name, latest valid hash and validation error of a PayloadStatusV1 object."""
    return _native.engine_read_payload_status(status)


def read_forkchoice_response(
    response: dict[str, Any],
) -> tuple[ForkchoiceStatusName, bytes | None, str | None, bytes | None]:
    """The status, latest valid hash, validation error and payload ID of a forkchoice response."""
    return _native.engine_read_forkchoice_response(response)


def read_get_payload_result(method: str, fork: str, result: dict[str, Any]) -> dict[str, Any]:
    """The result of an `engine_getPayload` method at a fork, read and written back as JSON."""
    return _native.engine_read_get_payload_result(method, fork, result)


def read_payload_bodies_result(method: str, result: Any) -> list[dict[str, Any] | None]:
    """The result of an `engine_getPayloadBodiesByHash` or `ByRange` method, read and written."""
    return _native.engine_read_payload_bodies_result(method, result)


def read_get_blobs_result(method: str, result: Any) -> list[dict[str, Any] | None] | None:
    """The result of an `engine_getBlobs` method, read and written back as JSON."""
    return _native.engine_read_get_blobs_result(method, result)


def exchange_transition_configuration(
    terminal_total_difficulty: int,
    terminal_block_hash: bytes,
    terminal_block_number: int,
    method: str,
    params: Params,
) -> dict[str, Any]:
    """The answer to an `engine_exchangeTransitionConfigurationV1` call at a configured node."""
    request = {"jsonrpc": "2.0", "id": 1, "method": method, "params": params}
    return _native.engine_exchange_transition_configuration(
        terminal_total_difficulty, terminal_block_hash, terminal_block_number, request
    )


def exchange_capabilities(method: str, params: Params) -> list[str]:
    """The answer to an `engine_exchangeCapabilities` call: the methods that EthLib defines."""
    request = {"jsonrpc": "2.0", "id": 1, "method": method, "params": params}
    return _native.engine_exchange_capabilities(request)


def get_client_version(
    code: str, name: str, version: str, commit: bytes, method: str, params: Params
) -> list[dict[str, str]]:
    """The answer to an `engine_getClientVersionV1` call at a node with a 4-byte commit."""
    request = {"jsonrpc": "2.0", "id": 1, "method": method, "params": params}
    return _native.engine_get_client_version(code, name, version, commit, request)


def run_node(
    config: dict[str, Any],
    state: bytes,
    anchor: RecentBlock,
    requests: Sequence[dict[str, Any]],
    *,
    terminal_total_difficulty: int = 0,
    total_difficulty: int = 0,
) -> list[dict[str, Any]]:
    """The response to each request of a script, with the forkchoice state and custody after it."""
    # The node starts from the anchor, valid, as its head, with `state` after it.
    # `total_difficulty` is that of the anchor, which counts only before Paris.
    name, header, ommers = anchor
    return _native.engine_run_node(
        config,
        state,
        (name, header, list(ommers)),
        terminal_total_difficulty,
        total_difficulty,
        list(requests),
    )


def error_object(code: int) -> str:
    """The JSON text of the error object of the Engine API error with a code, such as 38006."""
    return _native.engine_error_object(code)


def rewrite_params(method: str, params: Params) -> list[Any]:
    """The parameters of an Engine API request, read by the decoder and written by the writer."""
    # The writer writes lowercase hex and quantities without leading zeros.
    # From version 4 of engine_forkchoiceUpdated it writes the custody columns, as `null` if absent.
    return _native.engine_rewrite_params(method, params)


def prepare_execution_payload(
    name: str,
    fork: str,
    state: bytes,
    safe_block_hash: bytes,
    finalized_block_hash: bytes,
    suggested_fee_recipient: bytes,
    pow_chain: Sequence[bytes] | None = None,
    # `Any`, because `dict` is invariant in its values.
    config: dict[str, Any] | None = None,
) -> dict[str, Any] | None:
    """The forkchoice update and payload attributes of a proposer, or None when it asks nothing."""
    return _native.engine_prepare_execution_payload(
        name,
        fork,
        state,
        config,
        safe_block_hash,
        finalized_block_hash,
        suggested_fee_recipient,
        [] if pow_chain is None else list(pow_chain),
    )


def prepare_execution_payload_gloas(
    name: str,
    fork: str,
    anchor_state: bytes,
    anchor_block: bytes,
    steps: Sequence[ForkChoiceStep],
    head_root: bytes,
    head_status: int,
    state: bytes,
    safe_block_hash: bytes,
    suggested_fee_recipient: bytes,
    target_gas_limit: int,
    custody_columns: bytes | None = None,
    verify: bool = True,
    # `Any`, because `dict` is invariant in its values.
    config: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """
    Gloas to PQ: the forkchoice update and payload attributes of a proposer on a store.

    Replay uses the EIP-8560 settings of `consensus.fork_choice` in `config`.
    A missing required Izar epoch raises ProposerError with code 0.

    At PQ, a replay with `verify=True` checks STARK proofs too, through the `pq` extra.
    """
    # The steps take the form of those of `consensus.fork_choice`, which build the store.
    # The head status is 0 for empty, 1 for full and 2 for pending.
    # The finalized block hash is that of the store.
    # The custody columns are the 16 bytes of `consensus.get_custody_column_bits`, or None.
    return _native.engine_prepare_execution_payload_gloas(
        name,
        fork,
        anchor_state,
        anchor_block,
        list(steps),
        head_root,
        head_status,
        state,
        safe_block_hash,
        suggested_fee_recipient,
        target_gas_limit,
        custody_columns,
        verify,
        config,
    )


def payload_attributes_event(
    name: str,
    fork: str,
    state: bytes,
    safe_block_hash: bytes,
    finalized_block_hash: bytes,
    suggested_fee_recipient: bytes,
    pow_chain: Sequence[bytes] | None = None,
    # `Any`, because `dict` is invariant in its values.
    config: dict[str, Any] | None = None,
    *,
    terminal_number: int = 0,
) -> tuple[str, str] | None:
    """Bellatrix to Fulu: the Beacon API payload attributes event of a proposer, or None."""
    # The event is the name of its topic and the text of its JSON data.
    # It is None when the proposer asks for nothing, before the merge.
    # The terminal number is that of the terminal PoW block, taken on trust before the merge.
    return _native.engine_payload_attributes_event(
        name,
        fork,
        state,
        config,
        safe_block_hash,
        finalized_block_hash,
        suggested_fee_recipient,
        [] if pow_chain is None else list(pow_chain),
        terminal_number,
    )


def payload_attributes_event_gloas(
    name: str,
    fork: str,
    anchor_state: bytes,
    anchor_block: bytes,
    steps: Sequence[ForkChoiceStep],
    head_root: bytes,
    head_status: int,
    state: bytes,
    safe_block_hash: bytes,
    suggested_fee_recipient: bytes,
    target_gas_limit: int,
    verify: bool = True,
    # `Any`, because `dict` is invariant in its values.
    config: dict[str, Any] | None = None,
) -> tuple[str, str]:
    """
    Gloas: the Beacon API payload attributes event of a proposer on a store.

    Replay uses the EIP-8560 settings of `consensus.fork_choice` in `config`.
    A missing required Izar epoch raises ProposerError with code 0.
    """
    # The arguments are those of `prepare_execution_payload_gloas`, without custody columns.
    # The event reads the state of the attributes, the one on which the proposer builds.
    return _native.engine_payload_attributes_event_gloas(
        name,
        fork,
        anchor_state,
        anchor_block,
        list(steps),
        head_root,
        head_status,
        state,
        safe_block_hash,
        suggested_fee_recipient,
        target_gas_limit,
        verify,
        config,
    )


def finalized_execution_block_hash(
    name: str,
    fork: str,
    anchor_state: bytes,
    anchor_block: bytes,
    steps: Sequence[ForkChoiceStep],
    verify: bool = True,
    # `Any`, because `dict` is invariant in its values.
    config: dict[str, Any] | None = None,
) -> bytes:
    """
    Bellatrix to PQ: the finalized block hash of an update on a store, or ForkChoiceError.

    Replay uses the EIP-8560 settings of `consensus.fork_choice` in `config`.
    A missing required Izar epoch raises ForkChoiceError with code 0.

    At PQ, a replay with `verify=True` checks STARK proofs too, through the `pq` extra.
    """
    # The steps take the form of those of `consensus.fork_choice`, which build the store.
    return _native.engine_finalized_execution_block_hash(
        name, fork, anchor_state, anchor_block, list(steps), verify, config
    )


__all__ = [
    "ForkchoiceStatusName",
    "Params",
    "PayloadStatusName",
    "jwt_build",
    "jwt_check",
    "new_payload",
    "new_payload_on_chain",
    "new_payload_routes",
    "build_payload",
    "forkchoice_updated",
    "get_blobs",
    "PoolEntry",
    "get_payload",
    "PayloadEntry",
    "get_payload_bodies",
    "BodyEntry",
    "rewrite_params",
    "read_payload_status",
    "read_forkchoice_response",
    "read_get_payload_result",
    "read_payload_bodies_result",
    "read_get_blobs_result",
    "exchange_transition_configuration",
    "exchange_capabilities",
    "get_client_version",
    "run_node",
    "error_object",
    "WithdrawalEntry",
    "prepare_execution_payload",
    "prepare_execution_payload_gloas",
    "payload_attributes_event",
    "payload_attributes_event_gloas",
    "finalized_execution_block_hash",
    "EngineError",
    "JwtError",
    "ProposerError",
]
