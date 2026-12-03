"""The BIP-39 seed of a mnemonic sentence and a passphrase."""

from ethlib.cryptography._native import bip39_seed as native_bip39_seed

# The sentence, the passphrase and the seed are secret.
# EthLib makes no constant-time claim.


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
    "mnemonic_to_seed",
]
