"""Verification for the leanSPHINCS signature scheme used by EIP-8141."""

from ethlib.cryptography._native import (
    LEANSPHINCS_MESSAGE_LEN as MESSAGE_LEN,
    LEANSPHINCS_PUBLIC_KEY_LEN as PUBLIC_KEY_LEN,
    LEANSPHINCS_SIGNATURE_LEN as SIGNATURE_LEN,
    leansphincs_verify,
)
from ethlib.errors import BindingError

# A public key is 36 bytes: PK.seed then PK.root, 18 bytes each.
# A message is 36 bytes, and a signature 5646 bytes.
#
# An argument that is not bytes raises `TypeError`.
# Bytes of any other length raise `BindingError`, a `ValueError` with code 0.


def verify(public_key: bytes, message: bytes, signature: bytes) -> bool:
    """Whether the signature of the message is valid under the public key."""
    return leansphincs_verify(public_key, message, signature)


__all__ = ["verify", "PUBLIC_KEY_LEN", "MESSAGE_LEN", "SIGNATURE_LEN", "BindingError"]
