"""leanSPHINCS verification, the hash-based signature scheme that leanVM defines."""

from ethlib.cryptography._native import leansphincs_verify
from ethlib.errors import BindingError

# A public key is 32 bytes: PK.seed then PK.root, 16 bytes each.
# A message is 32 bytes, and a signature 7740 bytes.
#
# An argument that is not bytes raises `TypeError`.
# Bytes of any other length raise `BindingError`, a `ValueError` with code 0.


def verify(public_key: bytes, message: bytes, signature: bytes) -> bool:
    """Whether the signature of the message is valid under the public key, by leanVM's check."""
    return leansphincs_verify(public_key, message, signature)


__all__ = ["verify", "BindingError"]
