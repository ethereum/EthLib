"""Gossip on the consensus layer: the message ID, the payload of a message and the RPC."""

# Every domain links into one extension module.
# That module lives in the `cryptography` package.
from ethlib.cryptography import _native


def message_id(fork: str, topic: bytes, data: bytes, *, max_payload_size: int) -> bytes:
    """The 20-byte message ID of a message on a topic of a fork, given the payload cap."""
    # Data whose Snappy preamble declares more than the cap is hashed as raw data.
    return _native.gossip_message_id(fork, max_payload_size, topic, data)


def decode_payload(max_payload_size: int, type_bound: int, data: bytes) -> bytes:
    """The SSZ bytes of the data of a message, given the payload cap and its type's size bound."""
    return _native.gossip_decode_payload(max_payload_size, type_bound, data)


__all__ = [
    "decode_payload",
    "message_id",
    "router",
    "rpc",
]
