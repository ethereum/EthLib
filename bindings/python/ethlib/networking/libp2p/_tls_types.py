"""The shared Python shapes of the certificate policy of libp2p TLS."""

from typing import Literal, TypeAlias, TypedDict

# The host-key types whose signatures EthLib checks.
HostAlgorithm: TypeAlias = Literal["secp256k1", "p256"]

# The certificate self-signature algorithms EthLib checks: ECDSA on P-256 with SHA-256.
CertificateAlgorithm: TypeAlias = Literal["p256_sha256"]


class Policy(TypedDict):
    """The accepted host and certificate algorithms, and whether to reject unique IDs."""

    host_algorithms: list[HostAlgorithm]
    certificate_algorithms: list[CertificateAlgorithm]
    reject_unique_ids: bool


__all__ = ["CertificateAlgorithm", "HostAlgorithm", "Policy"]
