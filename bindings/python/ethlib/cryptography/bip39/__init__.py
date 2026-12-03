"""BIP-39 mnemonic sentences: from entropy, back to entropy, and to a seed."""

from ethlib.cryptography._native import (
    bip39_entropy_to_mnemonic as native_entropy_to_mnemonic,
    bip39_mnemonic_to_entropy as native_mnemonic_to_entropy,
    bip39_seed as native_bip39_seed,
)
from ethlib.errors import Bip39Error

# The entropy, the sentence, the passphrase and the seed are secret.
# EthLib makes no constant-time claim.


def entropy_to_mnemonic(entropy: bytes) -> str:
    """
    The English sentence of the entropy, BIP-39 "Generating the mnemonic".

    The entropy has 16, 20, 24, 28 or 32 bytes; any other length raises `Bip39Error`.
    """
    # The extension reports a wrong type as a mnemonic error, so the type is checked here.
    if not isinstance(entropy, bytes):
        raise TypeError("entropy must be bytes")
    return native_entropy_to_mnemonic(entropy)


def mnemonic_to_entropy(mnemonic: str) -> bytes:
    """
    The entropy of an English sentence, after checking its words and its checksum.

    The words are separated by single spaces, and compared with the English list exactly.

    A wrong word count, an unknown word or a wrong checksum raises `Bip39Error`.

    A non-`str` argument raises `TypeError`, and a lone surrogate raises `UnicodeEncodeError`.
    """
    # The extension reports a wrong type as a mnemonic error, so the type is checked here.
    if not isinstance(mnemonic, str):
        raise TypeError("mnemonic must be str")
    return native_mnemonic_to_entropy(mnemonic)


def mnemonic_to_seed(mnemonic: str, passphrase: str = "") -> bytes:
    """
    The 64-byte seed of BIP-39 "From mnemonic to seed".

    Any sentence gives a seed: neither its checksum nor its words are checked.

    Both strings are normalized to NFKD before PBKDF2-HMAC-SHA-512.

    A non-`str` argument raises `TypeError`, and a lone surrogate raises `UnicodeEncodeError`.
    """
    # The extension reports a wrong type as a derivation error, so the types are checked here.
    if not isinstance(mnemonic, str):
        raise TypeError("mnemonic must be str")
    if not isinstance(passphrase, str):
        raise TypeError("passphrase must be str")
    return native_bip39_seed(mnemonic, passphrase)


__all__ = [
    "Bip39Error",
    "entropy_to_mnemonic",
    "mnemonic_to_entropy",
    "mnemonic_to_seed",
]
