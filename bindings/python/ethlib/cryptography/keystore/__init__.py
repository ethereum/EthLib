"""ERC-2335 keystores: writing, decryption and the Unicode password preparation."""

from typing import Final

from ethlib.cryptography import _native
from ethlib.errors import KeystoreError

# Default bound on the modeled buffers of key derivation: 2^30 bytes.
# The ERC-2335 scrypt example needs about a quarter of it.
MAX_MEMORY: Final = 2**30

# Default work bound of key derivation, in SHA-256 compressions and Salsa20/8 cores of 64 bytes.
# 2^24 is about twice the ERC-2335 scrypt example.
MAX_WORK: Final = 2**24


def nfkd(text: str) -> str:
    """Normalize text with Unicode 16.0.0 NFKD."""
    return _native.keystore_nfkd(text)


def password_bytes(password: str) -> bytes:
    """Normalize a password, strip controls and encode UTF-8 as ERC-2335 requires."""
    return _native.keystore_password(password)


def decrypt(
    keystore: str, password: str, *, max_memory: int = MAX_MEMORY, max_work: int = MAX_WORK
) -> bytes:
    """Decrypt ERC-2335 JSON text within the given KDF bounds, or raise the failed step's error."""
    return _native.keystore_decrypt(keystore, password, max_memory, max_work)


def encrypt(kdf: str, metadata: str, iv: bytes, password: str, secret: bytes) -> str:
    """Write ERC-2335 JSON text of a secret, from a KDF module and metadata as JSON text."""
    return _native.keystore_encrypt(kdf, metadata, iv, password, secret)


__all__ = [
    "MAX_MEMORY",
    "MAX_WORK",
    "nfkd",
    "password_bytes",
    "decrypt",
    "encrypt",
    "KeystoreError",
]
