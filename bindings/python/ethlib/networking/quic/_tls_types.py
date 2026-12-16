"""The shared Python shapes of TLS handshake messages, extension payloads and handshake states."""

from typing import Literal, TypeAlias, TypedDict

from ethlib.networking.libp2p._tls_types import Policy as CertificatePolicy


class Extension(TypedDict):
    """An extension type and its exact data, in RFC 9846 §4.3 wire order."""

    kind: int
    data: bytes


class ClientHello(TypedDict):
    """The variable fields of a TLS 1.3 ClientHello, RFC 9846 §4.2.2."""

    random: bytes
    legacy_session_id: bytes
    cipher_suites: list[int]
    extensions: list[Extension]


class ServerHello(TypedDict):
    """The variable fields shared by ServerHello and HelloRetryRequest, RFC 9846 §4.2.3."""

    random: bytes
    legacy_session_id_echo: bytes
    cipher_suite: int
    extensions: list[Extension]


class CertificateEntry(TypedDict):
    """Opaque certificate bytes and per-certificate extensions, RFC 9846 §4.5.1."""

    data: bytes
    extensions: list[Extension]


class Certificate(TypedDict):
    """A request context and a certificate list, including an empty client list."""

    context: bytes
    entries: list[CertificateEntry]


class CertificateRequest(TypedDict):
    """A certificate request context and its extensions, RFC 9846 §4.4.2."""

    context: bytes
    extensions: list[Extension]


class KeyShareEntry(TypedDict):
    """A named group and its opaque key-exchange bytes, RFC 9846 §4.3.8."""

    group: int
    key_exchange: bytes


# Algorithm identifiers are two-byte integers, without a supported-algorithm profile.
Message: TypeAlias = (
    tuple[Literal["client_hello"], ClientHello]
    | tuple[Literal["server_hello"], ServerHello]
    | tuple[Literal["encrypted_extensions"], list[Extension]]
    | tuple[Literal["certificate_request"], CertificateRequest]
    | tuple[Literal["certificate"], Certificate]
    | tuple[Literal["certificate_verify"], int, bytes]
    | tuple[Literal["finished"], bytes]
)

PayloadForm: TypeAlias = Literal[
    "supported_versions",
    "selected_version",
    "supported_groups",
    "signature_algorithms",
    "client_key_share",
    "server_key_share",
    "retry_key_share",
    "alpn",
    "quic_transport_parameters",
]

Payload: TypeAlias = (
    tuple[Literal["supported_versions", "supported_groups", "signature_algorithms"], list[int]]
    | tuple[Literal["selected_version", "retry_key_share"], int]
    | tuple[Literal["client_key_share"], list[KeyShareEntry]]
    | tuple[Literal["server_key_share"], KeyShareEntry]
    | tuple[Literal["alpn"], list[bytes]]
    | tuple[Literal["quic_transport_parameters"], bytes]
)


Level: TypeAlias = Literal["initial", "handshake", "application"]
Phase: TypeAlias = Literal[
    "server_hello",
    "encrypted_extensions",
    "certificate_request",
    "server_certificate",
    "server_certificate_verify",
    "server_finished",
    "client_hello",
    "client_certificate",
    "client_certificate_verify",
    "client_finished",
    "complete",
]


class FlightMessage(TypedDict):
    """One complete handshake message and its QUIC CRYPTO encryption level."""

    level: Level
    data: bytes


class Policy(TypedDict):
    """Accepted algorithms and certificate checks, without a default application profile."""

    cipher_suites: list[int]
    groups: list[int]
    signature_schemes: list[int]
    certificates: CertificatePolicy
    reject_legacy_session_id: bool


class EphemeralKey(TypedDict):
    """A named group and its 32-byte private input for one handshake."""

    group: int
    secret: bytes


class Config(TypedDict):
    """One endpoint's policy, credentials and fresh ephemeral keys, for one handshake only."""

    policy: Policy
    now: int
    certificates: list[bytes]
    signing_key: bytes
    random: bytes
    ephemeral_keys: list[EphemeralKey]
    initial_shares: list[int]
    transport_parameters: bytes


class Transcript(TypedDict):
    """The exact sent and received handshake bytes, and whether a retry occurred."""

    bytes: bytes
    retried: bool


class Retry(TypedDict):
    """The suite, optional requested group and optional cookie fixed by a retry."""

    suite: int
    group: int | None
    cookie: Extension | None


class TrafficSecrets(TypedDict):
    """The no-PSK SHA-256 key schedule through the first application traffic generation."""

    early: bytes
    handshake: bytes
    main: bytes
    client_handshake: bytes
    server_handshake: bytes
    client_application: bytes
    server_application: bytes


class Negotiated(TypedDict):
    """Negotiated algorithms, ECDHE output, transcript boundaries and traffic secrets."""

    suite: int
    group: int
    shared_secret: bytes
    hello_transcript: bytes
    server_transcript: bytes
    secrets: TrafficSecrets


class State(TypedDict):
    """Saved inputs returned by initialization and successful handshake steps."""

    phase: Phase
    transcript: Transcript
    hello: ClientHello | None
    retry: Retry | None
    negotiated: Negotiated | None
    peer_chain: list[bytes]
    request: CertificateRequest | None


class Completion(TypedDict):
    """The certificate-derived peer identity, its chain and the negotiated key schedule."""

    peer_id: bytes
    peer_chain: list[bytes]
    negotiated: Negotiated


class Step(TypedDict):
    """The next state, outgoing messages and an optional completion."""

    state: State
    output: list[FlightMessage]
    completion: Completion | None


__all__ = [
    "Certificate",
    "CertificateEntry",
    "CertificateRequest",
    "ClientHello",
    "Completion",
    "Config",
    "EphemeralKey",
    "Extension",
    "FlightMessage",
    "KeyShareEntry",
    "Level",
    "Message",
    "Negotiated",
    "Payload",
    "PayloadForm",
    "Phase",
    "Policy",
    "Retry",
    "ServerHello",
    "State",
    "Step",
    "TrafficSecrets",
    "Transcript",
]
