"""Four consensus exports with the stand-in for STARK proofs of the source of the PQ vectors."""

# The PQ vectors come from the consensus-specs pq branch at 901d0903.
# Its tests prove no signature with a STARK, but with a reference stand-in:
# https://github.com/ethereum/consensus-specs/blob/901d0903e7f59fba1243f9ad3bd8e2d490560360/tests/core/pyspec/eth_consensus_specs/utils/stark.py
#
# There a proof is the leanXMSS signature of each key of each statement, end to end.
# Its check verifies each signature in turn, and leaves no byte after the last one.
# The invalid cases of the vectors break such proofs, so only a check of that form rejects them.
#
# EthLib keeps the check of a STARK proof abstract, and its exports accept every proof.
# These exports put the stand-in in that place, and keep the other checks of the bindings.
# The stand-in is no STARK and proves nothing beyond the signatures.
# So no function of the package calls these exports: only the tests of the vectors do.

from collections.abc import Sequence
from typing import Any

from ethlib import consensus
from ethlib.cryptography import _native


def process_operation(
    name: str,
    fork: str,
    handler: str,
    pre: bytes,
    operation: bytes,
    verify: bool = True,
    # `Any`, because `dict` is invariant in its values.
    config: dict[str, Any] | None = None,
    execution_valid: bool = True,
) -> bytes:
    """`consensus.process_operation`, with the stand-in for STARK proofs."""
    return _native.consensus_pyspec_stark_process_operation(
        name, fork, handler, pre, operation, config, verify, execution_valid
    )


def state_transitions(
    name: str,
    fork: str,
    pre: bytes,
    blocks: Sequence[bytes],
    verify: bool = True,
    # `Any`, because `dict` is invariant in its values.
    config: dict[str, Any] | None = None,
) -> bytes:
    """`consensus.state_transitions`, with the stand-in for STARK proofs."""
    return _native.consensus_pyspec_stark_state_transitions(
        name, fork, pre, list(blocks), config, verify
    )


def fork_choice(
    name: str,
    fork: str,
    anchor_state: bytes,
    anchor_block: bytes,
    steps: Sequence[consensus.ForkChoiceStep],
    verify: bool = True,
    # `Any`, because `dict` is invariant in its values.
    config: dict[str, Any] | None = None,
) -> list[list[consensus.StepRead | consensus.ForkChoiceError | None]]:
    """`consensus.fork_choice`, with the stand-in for STARK proofs."""
    return _native.consensus_pyspec_stark_fork_choice(
        name, fork, anchor_state, anchor_block, list(steps), verify, config
    )


def gossip_validation(
    name: str,
    fork: str,
    anchor_state: bytes,
    anchor_block: bytes,
    topic: str,
    messages: Sequence[tuple[int, int, bytes] | tuple[int, int, bytes, str]],
    verify: bool = True,
    # `Any`, because `dict` is invariant in its values.
    config: dict[str, Any] | None = None,
    blocks: Sequence[
        tuple[int, int | None, bytes]
        | tuple[int, int | None, bytes, bytes | None]
        | tuple[int, int | None, bytes, bytes | None, bool]
    ]
    | None = None,
    finalized: tuple[int, bytes] | None = None,
) -> list[tuple[str, str | None]]:
    """`consensus.gossip_validation`, with the stand-in for STARK proofs."""
    return _native.consensus_pyspec_stark_gossip_validation(
        name,
        fork,
        anchor_state,
        anchor_block,
        list(blocks or []),
        finalized,
        topic,
        list(messages),
        config,
        verify,
    )
