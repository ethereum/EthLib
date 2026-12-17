"""Multiaddrs of ip4, ip6, tcp, udp, quic-v1 and p2p, in binary and text form."""

# Every domain links into one extension module.
# That module lives in the `cryptography` package.
from ethlib.cryptography import _native
from ethlib.errors import MultiaddrError


def from_text(text: str) -> bytes:
    """The binary form of the multiaddr that a text such as `/ip4/1.2.3.4/tcp/30303` names."""
    return _native.libp2p_multiaddr_from_text(text)


def to_text(multiaddr: bytes) -> str:
    """The text form of a binary multiaddr."""
    return _native.libp2p_multiaddr_to_text(multiaddr)


__all__ = ["MultiaddrError", "from_text", "to_text"]
