"""The stub of the extension types the calls that the extension accepts, and no other."""

from typing import TYPE_CHECKING

from ethlib.consensus import ApiAnswer, ApiQuery, DepositTree, ForkChoiceStep
from ethlib.cryptography import _native
from ethlib.networking import discv5
from ethlib.networking.quic import handshake

# Only the type checker reads these calls; typing.assert_type is missing on Python 3.10.
if TYPE_CHECKING:
    from typing import assert_type

    def check_native_signatures(
        config: handshake.Config,
        state: handshake.State,
        message: handshake.FlightMessage,
        node: discv5.LocalNode,
        randoms: discv5.Randoms,
        node_state: discv5.NodeState,
        steps: list[ForkChoiceStep],
        queries: list[ApiQuery],
    ) -> None:
        assert_type(_native.ENR_MAX_RECORD_SIZE, int)
        assert_type(_native.quic_tls_client_start(config), handshake.Step)
        assert_type(_native.quic_tls_server_start(config), handshake.State)
        assert_type(_native.quic_tls_server_step(config, state, message), handshake.Step)
        assert_type(
            _native.discv5_node_step(node, randoms, 0, node_state, b"", 0, b""),
            tuple[discv5.NodeState, list[bytes]],
        )
        assert_type(
            _native.consensus_api_resolve("mainnet", "deneb", b"", b"", steps, True, queries),
            list[ApiAnswer],
        )
        assert_type(_native.consensus_deposit_tree_new(), DepositTree)

        # Each of these fails at run time, so each must stay a type error.
        _ = _native.ENR_MAX_RECROD_SIZE  # ty: ignore[missing-attribute]
        _ = _native.ForkChoiceError  # ty: ignore[missing-attribute]
        _native.bls_sign(secret_key=b"", message=b"")  # ty: ignore[positional-only-parameter-as-kwarg]
        _native.quic_tls_server_step(state, config, message)  # ty: ignore[invalid-argument-type]
