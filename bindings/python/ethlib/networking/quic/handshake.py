"""Pure libp2p QUIC certificate handshakes with explicit algorithm policies and private inputs."""

from ethlib.cryptography import _native
from ethlib.errors import TlsStepError as TlsStepError
from ethlib.networking.quic._tls_types import (
    Completion as Completion,
    Config as Config,
    EphemeralKey as EphemeralKey,
    FlightMessage as FlightMessage,
    Level as Level,
    Negotiated as Negotiated,
    Phase as Phase,
    Policy as Policy,
    Retry as Retry,
    State as State,
    Step as Step,
    TrafficSecrets as TrafficSecrets,
    Transcript as Transcript,
)


def client_start(config: Config) -> Step:
    """Return the ClientHello flight and the state that awaits ServerHello."""
    return _native.quic_tls_client_start(config)


def server_start(config: Config) -> State:
    """Validate local inputs and wait for ClientHello under an explicit policy."""
    return _native.quic_tls_server_start(config)


def client_step(
    config: Config, expected_peer_id: bytes, state: State, message: FlightMessage
) -> Step:
    """Process a server message and check the dialled peer ID."""
    return _native.quic_tls_client_step(config, expected_peer_id, state, message)


def server_step(config: Config, state: State, message: FlightMessage) -> Step:
    """Process a client message and require the libp2p client certificate."""
    return _native.quic_tls_server_step(config, state, message)


__all__ = [
    "Completion",
    "Config",
    "EphemeralKey",
    "FlightMessage",
    "Level",
    "Negotiated",
    "Phase",
    "Policy",
    "Retry",
    "State",
    "Step",
    "TlsStepError",
    "TrafficSecrets",
    "Transcript",
    "client_start",
    "client_step",
    "server_start",
    "server_step",
]
