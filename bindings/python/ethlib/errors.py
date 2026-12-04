"""The exceptions that the specification raises through the bindings."""

import sys
from collections.abc import Callable
from typing import TYPE_CHECKING, TypeVar

# `typing.override` is in the standard library from Python 3.12, and the package supports 3.10.
# Only the type checker reads `typing_extensions`, which the package does not depend on.
if sys.version_info >= (3, 12):
    from typing import override as _override
elif TYPE_CHECKING:
    from typing_extensions import override as _override
else:
    _Method = TypeVar("_Method", bound=Callable[..., object])

    def _override(method: _Method, /) -> _Method:
        """Mark the method as an override, as `typing.override` does."""
        method.__override__ = True
        return method


# Each primitive has one exception class.
# `KeyDerivationError` alone subclasses another, `BlsError`, so a BLS handler also catches it.
# Each class also derives from `RuntimeError`, `ValueError` or both.
# So a caller can catch a failure with `except ValueError` or `except RuntimeError`.
#
# The Lean type of the error defines the code, one for each constructor.
# A new constructor takes a new code, so that each code keeps its meaning.
#
# Code 0 is a failure that the export reports without a Lean error code.
# Examples are an unknown name, and an input that the export reads before the specification runs.
# No Lean error type uses code 0.
#
# The bindings check the type, the length and the range of some arguments before Lean runs.
# A wrong type raises `TypeError`, and a wrong length `ValueError`.
# An integer out of its range raises `OverflowError`.
# None of them carries a code.
#
# An export of typed values reads its arguments in Lean instead.
# An argument that Lean cannot read raises the error class of the method, with code 0.
# A negative or too large `int`, too many parts or bytes, or deep nesting raises `ValueError`.
# A value of a type that cannot cross, such as a `float` or a `bytearray`, raises `TypeError`.
class EthLibError(Exception):
    """An error of the specification, with its code and its message."""

    code: int
    message: str

    def __init__(self, code: int, message: str) -> None:
        """Keep the code and the message of the Lean error."""
        super().__init__(message)
        self.code = code
        self.message = message

    @_override
    def __reduce__(
        self,
    ) -> tuple[
        Callable[..., object], tuple[type["EthLibError"], tuple[object, ...]], dict[str, object]
    ]:
        """Rebuild the error from its class, arguments and attributes, without `__init__`."""
        # As for `BaseException`, a subclass with another constructor signature still copies.
        return _rebuild, (type(self), self.args), self.__dict__


def _rebuild(cls: type[EthLibError], args: tuple[object, ...]) -> EthLibError:
    """Create an error of the class with these arguments, as `BaseException` does when unpickled."""
    return cls.__new__(cls, *args)


class KzgError(EthLibError, RuntimeError):
    """A KZG operation rejected its input."""


class BlsError(EthLibError, ValueError, RuntimeError):
    """A BLS operation rejected its input."""


class KeyDerivationError(BlsError):
    """
    A derivation from an ERC-2334 path, or the building of a validator path, failed.

    Derivation errors keep their BLS codes, and path errors have codes from 101.

    An argument that Lean cannot read has code 0.
    """


class XmssError(EthLibError, ValueError, RuntimeError):
    """A leanXMSS operation rejected its input."""


class SphincsError(EthLibError, RuntimeError):
    """A leanSPHINCS operation rejected its input."""


class Secp256k1Error(EthLibError, ValueError):
    """A secp256k1 operation rejected its input."""


class Secp256r1Error(EthLibError, ValueError):
    """secp256r1 verification rejected the bytes of its input."""


class EnrError(EthLibError, ValueError):
    """A node record, or its text form, was rejected."""


class KeccakError(EthLibError, ValueError):
    """The Keccak-f[1600] permutation rejected its state."""


class EthashError(EthLibError, ValueError):
    """An Ethash export rejected an argument, such as its cache."""


class ReqRespError(EthLibError, ValueError):
    """A request or a response, or a fork name, was rejected."""


class ConsensusError(EthLibError, ValueError):
    """A custody selection failed (codes 1-3), or a name is unknown (code 0)."""


class TransitionError(EthLibError, ValueError):
    """A step of the beacon state transition rejected its state or its block."""


class WeakSubjectivityError(EthLibError, ValueError):
    """The weak subjectivity period or the staleness check of a checkpoint has no answer."""


class DepositTreeError(EthLibError, ValueError):
    """A deposit tree or its snapshot rejected an operation."""


class ValidatorDutyError(EthLibError, ValueError):
    """A duty of an honest validator has no result for its state or its input."""


class ProposerError(EthLibError, ValueError):
    """A step of an honest proposer has no result for its state or its input."""


class SlashingProtectionError(EthLibError, ValueError):
    """An interchange file does not read, or a signer must refuse a file or a message."""


class KeymanagerError(EthLibError, ValueError):
    """A value or a request of the Keymanager API does not read."""


class RemoteSigningError(EthLibError, ValueError):
    """A document is not a request of the Remote-signing API."""


class LightClientError(EthLibError, ValueError):
    """A light client rejected a bootstrap or an update."""


class ForkChoiceError(EthLibError, ValueError):
    """The fork choice rejected its anchor, or a step could not be read."""


class HkdfError(EthLibError, ValueError):
    """HKDF rejected its input."""


class TlsHandshakeError(EthLibError, ValueError):
    """A TLS handshake codec or transcript rejected its input."""


class TlsStepError(EthLibError, ValueError):
    """A TLS handshake step failed, with its QUIC error code, or 0 for a malformed argument."""


class Tls13Error(EthLibError, ValueError):
    """A TLS 1.3 key derivation rejected its input."""


class Pbkdf2Error(EthLibError, ValueError):
    """PBKDF2 rejected its input."""


class Bip39Error(EthLibError, ValueError):
    """A BIP-39 entropy or mnemonic sentence was rejected."""


class ScryptError(EthLibError, ValueError):
    """scrypt or one of its steps rejected its input."""


class NoiseError(EthLibError, ValueError):
    """A Noise handshake, identity, frame or authenticated message was rejected."""


class X25519Error(EthLibError, ValueError):
    """An X25519 scalar or coordinate has the wrong size."""


class ChaCha20Poly1305Error(EthLibError, ValueError):
    """ChaCha20-Poly1305 rejected a size, index, counter, AAD length or authentication tag."""


class KeystoreError(EthLibError, ValueError):
    """An ERC-2335 keystore failed to decode, derive its key or decrypt."""


class ConcatKdfError(EthLibError, ValueError):
    """The Concatenation KDF rejected its input."""


class AesError(EthLibError, ValueError):
    """AES rejected a key or a block size (code 0), or GCM rejected its input (codes 1-6)."""


class BlockError(EthLibError, ValueError):
    """A header, block or receipt was rejected; the code names the failed check."""


class RlpError(EthLibError, ValueError):
    """RLP rejected its input, or no RLP type has the name given."""


class SszError(EthLibError, ValueError):
    """SSZ rejected a type, a value or its bytes, or could not read the JSON of one."""


class SnappyError(EthLibError, ValueError):
    """
    A Snappy block or framed stream was rejected, or an input was too long to compress.

    Block errors have codes from 1, and frame errors codes from 101.
    """


class VarintError(EthLibError, ValueError):
    """The bytes are not one minimal varint."""


class UvarintError(EthLibError, ValueError):
    """The bytes do not start with a multiformats unsigned varint, or a value is out of range."""


class QuicError(EthLibError, ValueError):
    """A QUIC header, packet number or frame is malformed, out of range, or not allowed there."""


class QuicProtectionError(EthLibError, ValueError):
    """A QUIC packet or Retry fails a check; code 8 is a reserved bit in an authenticated packet."""


class QuicVarintError(EthLibError, ValueError):
    """The bytes end before the QUIC integer they start, or a value is not below 2^62."""


class MultistreamError(EthLibError, ValueError):
    """The bytes do not start with a multistream-select message."""


class MplexError(EthLibError, ValueError):
    """
    The bytes do not start with an mplex frame, a frame is outside the format, or a side refuses it.

    Stream errors have codes from 101.
    """


class YamuxError(EthLibError, ValueError):
    """
    The bytes do not start with a yamux frame, a frame is outside the format, or a side refuses it.

    Stream errors have codes from 101.
    """


class TlsCertificateError(EthLibError, ValueError):
    """A libp2p TLS certificate or its peer authentication was rejected."""


class Libp2pIdentityError(EthLibError, ValueError):
    """A secp256k1 key, peer ID or secret of a libp2p identity was rejected."""


class GossipError(EthLibError, ValueError):
    """A gossip message or RPC was rejected, or its fork has no name; code 0 is a bad argument."""


class Discv5Error(EthLibError, ValueError):
    """A discv5 input was rejected, with the code of its error, or 0."""


class RlpxError(EthLibError, ValueError):
    """ECIES, the RLPx handshake or RLPx frames rejected its input."""


class Devp2pError(EthLibError, ValueError):
    """A message of the devp2p "p2p" capability was rejected."""


class Discv4Error(EthLibError, ValueError):
    """A discv4 packet was rejected, with the code of its error, or 0 for a bad argument."""


class DnsDiscError(EthLibError, ValueError):
    """An entry or a URL of an EIP-1459 node list was rejected."""


class ForkIdError(EthLibError, ValueError):
    """A node refused the fork identifier of a peer, or an input was malformed, with code 0."""


class EthWireError(EthLibError, ValueError):
    """
    An eth message, a Status or an answer of headers was rejected.

    Message errors have codes from 1, and Status errors codes from 101.

    Header errors have codes from 201, and transaction errors codes from 302.

    Session errors have codes from 701.

    A bad argument has code 0.
    """


class SnapError(EthLibError, ValueError):
    """A snap message or range answer was rejected, with its error code, or 0 for a bad argument."""


class Era1Error(EthLibError, ValueError):
    """An era1 file was rejected, with the code of its fault, or 0 for a bad argument."""


class E2hsError(EthLibError, ValueError):
    """An e2hs file was rejected, with the code of its fault, or 0 for a bad argument."""


class EreError(EthLibError, ValueError):
    """An ere file was rejected, with the code of its fault, or 0 for a bad argument."""


class EraError(EthLibError, ValueError):
    """An era file was rejected, with the code of its fault, or 0 for a bad argument."""


class TransactionError(EthLibError, ValueError):
    """A transaction or its network form was rejected, or a fork name is unknown."""


class VrfError(EthLibError, ValueError):
    """A VRF seed was not 32 bytes, with code 0."""


class EvmError(EthLibError, ValueError):
    """An EVM export rejected an argument, an opcode, an immediate byte or a CREATE preimage."""


class FeesError(EthLibError, ValueError):
    """A fee export got an unknown, blobless or unspecified fork, a bad transaction or argument."""


class TrieError(EthLibError, ValueError):
    """
    A trie has no root, a proof or a range does not verify, or an RLP input is malformed.

    Trie errors have codes from 1, proof errors from 101 and range errors from 201.
    Account proof errors have codes from 501, and a malformed input code 0.
    """


class StateError(EthLibError, ValueError):
    """The input of the state root was rejected."""


class PrecompileError(EthLibError, ValueError):
    """
    A precompile call failed, or no precompile has the address.

    The code names the precompile that failed, and code 0 means no precompile has the address.
    """


class EngineError(EthLibError, ValueError):
    """An Engine API method returned a JSON-RPC error, whose code is the negative of this code."""


class RpcError(EthLibError, ValueError):
    """
    An execution JSON-RPC parameter was rejected, with the JSON-RPC code without its sign.

    An unknown schema has code 0.
    """


class JwtError(EthLibError, ValueError):
    """An Engine API authentication token could not be built or checked."""


class ChainError(EthLibError, ValueError):
    """A chain configuration was malformed, with code 0, or a configuration file was refused."""


class BindingError(EthLibError, ValueError):
    """An error of an export of typed values, with code 0 when a value does not fit its argument."""


__all__ = [
    "EthLibError",
    "BindingError",
    "KzgError",
    "BlsError",
    "KeyDerivationError",
    "XmssError",
    "SphincsError",
    "Secp256k1Error",
    "Secp256r1Error",
    "EnrError",
    "PrecompileError",
    "StateError",
    "KeccakError",
    "EthashError",
    "ReqRespError",
    "ConsensusError",
    "TransitionError",
    "WeakSubjectivityError",
    "DepositTreeError",
    "ValidatorDutyError",
    "ProposerError",
    "SlashingProtectionError",
    "KeymanagerError",
    "RemoteSigningError",
    "LightClientError",
    "ForkChoiceError",
    "HkdfError",
    "Tls13Error",
    "TlsHandshakeError",
    "TlsStepError",
    "Pbkdf2Error",
    "Bip39Error",
    "ScryptError",
    "X25519Error",
    "NoiseError",
    "ChaCha20Poly1305Error",
    "KeystoreError",
    "ConcatKdfError",
    "AesError",
    "BlockError",
    "RlpError",
    "SnappyError",
    "SszError",
    "VarintError",
    "UvarintError",
    "QuicVarintError",
    "QuicProtectionError",
    "QuicError",
    "MultistreamError",
    "MplexError",
    "YamuxError",
    "Libp2pIdentityError",
    "TlsCertificateError",
    "GossipError",
    "Discv5Error",
    "RlpxError",
    "Devp2pError",
    "Discv4Error",
    "DnsDiscError",
    "ForkIdError",
    "EthWireError",
    "SnapError",
    "Era1Error",
    "E2hsError",
    "EreError",
    "EraError",
    "TransactionError",
    "VrfError",
    "TrieError",
    "EvmError",
    "FeesError",
    "EngineError",
    "RpcError",
    "JwtError",
    "ChainError",
]
