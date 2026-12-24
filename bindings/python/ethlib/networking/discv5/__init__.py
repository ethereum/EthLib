"""Node distances, handshake cryptography and packets of discv5."""

from collections.abc import Sequence
from typing import NamedTuple, TypedDict

# Every domain links into one extension module.
# That module lives in the `cryptography` package.
from ethlib.cryptography import _native
from ethlib.errors import Discv5Error
from ethlib.networking.discv5._types import (
    Challenge,
    FindnodeMessage,
    HandshakePacket,
    LocalNode,
    Message,
    MessagePacket,
    NodesMessage,
    NodeState,
    Packet,
    PendingRequest,
    PingMessage,
    PongMessage,
    Randoms,
    RegconfirmationMessage,
    RegtopicMessage,
    SentChallenge,
    Session,
    TalkreqMessage,
    TalkrespMessage,
    TopicnodesMessage,
    TopicqueryMessage,
    WhoareyouPacket,
)

# An invalid input raises `Discv5Error`, a `ValueError`.


class SessionKeys(NamedTuple):
    """The two 16-byte session keys of a handshake."""

    initiator_key: bytes
    recipient_key: bytes


class Handshake(TypedDict):
    """A handshake that node B reads, with its two session keys as one SessionKeys."""

    src_id: bytes
    record: bytes
    plaintext: bytes
    keys: SessionKeys


def log_distance(a: bytes, b: bytes) -> int:
    """The number of bits of the XOR of two node IDs, 0 for equal IDs."""
    return _native.discv5_log_distance(a, b)


def bucket_index(self_id: bytes, node_id: bytes) -> int | None:
    """The k-bucket of a node ID in the table of a node, or None for its own ID."""
    return _native.discv5_bucket_index(self_id, node_id)


def ecdh(secret_key: bytes, public_key: bytes) -> bytes:
    """The 33-byte shared secret: the compressed point of the secret key times the public key."""
    return _native.discv5_ecdh(secret_key, public_key)


def derive_keys(
    ephemeral_key: bytes,
    dest_pubkey: bytes,
    node_id_a: bytes,
    node_id_b: bytes,
    challenge_data: bytes,
) -> SessionKeys:
    """The session keys from the ephemeral key of node A and the public key of node B."""
    return SessionKeys(
        *_native.discv5_derive_keys(
            ephemeral_key, dest_pubkey, node_id_a, node_id_b, challenge_data
        )
    )


def id_sign(
    static_key: bytes, challenge_data: bytes, ephemeral_pubkey: bytes, node_id_b: bytes
) -> bytes:
    """The 64-byte ID signature r || s of node A."""
    return _native.discv5_id_sign(static_key, challenge_data, ephemeral_pubkey, node_id_b)


def id_verify(
    public_key: bytes,
    challenge_data: bytes,
    ephemeral_pubkey: bytes,
    node_id_b: bytes,
    signature: bytes,
) -> bool:
    """Whether an ID signature verifies under the public key of node A."""
    return _native.discv5_id_verify(
        public_key, challenge_data, ephemeral_pubkey, node_id_b, signature
    )


def decode_packet(dest_id: bytes, packet: bytes) -> Packet:
    """The fields of a packet that node dest_id reads, with message_ad its additional data."""
    return _native.discv5_decode_packet(dest_id, packet)


def reencode_packet(dest_id: bytes, packet: bytes) -> bytes:
    """The bytes of the decoded packet, written again by the encoder."""
    return _native.discv5_reencode_packet(dest_id, packet)


def encrypt_message(key: bytes, nonce: bytes, plaintext: bytes, ad: bytes) -> bytes:
    """AES-128-GCM of the plaintext, then the 16-byte tag."""
    return _native.discv5_encrypt_message(key, nonce, plaintext, ad)


def decrypt_message(key: bytes, nonce: bytes, message: bytes, ad: bytes) -> bytes:
    """The plaintext of an encrypted message that authenticates."""
    return _native.discv5_decrypt_message(key, nonce, message, ad)


def decode_message(plaintext: bytes) -> Message:
    """The type and the fields of a message plaintext."""
    return _native.discv5_decode_message(plaintext)


def answers_request(request: bytes, answer: bytes) -> bool:
    """Whether a message plaintext has the answer type of a request plaintext and its request ID."""
    return _native.discv5_answers_request(request, answer)


def node_step(
    node: LocalNode,
    randoms: Randoms,
    now: int,
    state: NodeState,
    ip: bytes,
    port: int,
    packet: bytes,
) -> tuple[NodeState, list[bytes]]:
    """A node's state after a packet from an endpoint at `now` milliseconds, and its answers."""
    return _native.discv5_node_step(node, randoms, now, state, ip, port, packet)


def node_send(
    node: LocalNode,
    randoms: Randoms,
    now: int,
    state: NodeState,
    node_id: bytes,
    ip: bytes,
    port: int,
    unknown_key: bytes,
    plaintext: bytes,
) -> tuple[NodeState, list[bytes]]:
    """A node's state after it sends a request to a peer at `now` milliseconds, and the packet."""
    return _native.discv5_node_send(
        node, randoms, now, state, node_id, ip, port, unknown_key, plaintext
    )


def talk_response(request: bytes) -> bytes:
    """The TALKRESP plaintext that a node with no protocol sends: the request ID, no response."""
    return _native.discv5_talk_response(request)


def nodes_match(recipient: bytes, distances: Sequence[int], records: Sequence[bytes]) -> bool:
    """Whether records verify and lie at the distances of a FINDNODE from its recipient."""
    return _native.discv5_nodes_match(recipient, list(distances), list(records))


def findnode_result(
    own_id: bytes,
    own_record: bytes,
    entries: Sequence[tuple[bytes, bytes, bool]],
    distances: Sequence[int],
) -> list[bytes]:
    """The records that a node returns for a FINDNODE, from the nodes that it has seen."""
    return _native.discv5_findnode_result(own_id, own_record, list(entries), list(distances))


def split_nodes(request_id: bytes, records: Sequence[bytes], per_message: int) -> list[bytes]:
    """The NODES plaintexts that carry records to a requester, `per_message` records in each."""
    return _native.discv5_split_nodes(request_id, list(records), per_message)


def reencode_message(plaintext: bytes) -> bytes:
    """The plaintext of the decoded message, written again by the encoder."""
    return _native.discv5_reencode_message(plaintext)


def make_whoareyou(
    dest_id: bytes, masking_iv: bytes, nonce: bytes, id_nonce: bytes, enr_seq: int
) -> tuple[bytes, bytes]:
    """Node B's WHOAREYOU packet for node dest_id, and its challenge data."""
    return _native.discv5_make_whoareyou(dest_id, masking_iv, nonce, id_nonce, enr_seq)


def read_whoareyou(dest_id: bytes, packet: bytes) -> Challenge:
    """The nonce, the ID nonce, the enr-seq and the challenge data of a WHOAREYOU packet."""
    return _native.discv5_read_whoareyou(dest_id, packet)


def seal_message(
    key: bytes,
    src_id: bytes,
    dest_id: bytes,
    masking_iv: bytes,
    nonce: bytes,
    plaintext: bytes,
) -> bytes:
    """An ordinary message packet from src_id to dest_id, under a 16-byte session key."""
    return _native.discv5_seal_message(key, src_id, dest_id, masking_iv, nonce, plaintext)


def open_message(key: bytes, src_id: bytes, dest_id: bytes, packet: bytes) -> bytes:
    """The plaintext of an ordinary message packet from src_id, under its session key."""
    return _native.discv5_open_message(key, src_id, dest_id, packet)


def seal_handshake(
    ephemeral_key: bytes,
    static_key: bytes,
    challenge_data: bytes,
    src_id: bytes,
    dest_id: bytes,
    dest_pubkey: bytes,
    masking_iv: bytes,
    nonce: bytes,
    record: bytes,
    plaintext: bytes,
) -> tuple[bytes, SessionKeys]:
    """Node A's handshake message packet for node B, and the session keys of node A."""
    packet, initiator_key, recipient_key = _native.discv5_seal_handshake(
        ephemeral_key,
        static_key,
        challenge_data,
        src_id,
        dest_id,
        dest_pubkey,
        masking_iv,
        nonce,
        record,
        plaintext,
    )
    return packet, SessionKeys(initiator_key, recipient_key)


def open_handshake(
    static_key: bytes, challenge_data: bytes, dest_id: bytes, src_pubkey: bytes, packet: bytes
) -> Handshake:
    """The source ID, the record, the plaintext and the session keys of a handshake packet."""
    opened = _native.discv5_open_handshake(static_key, challenge_data, dest_id, src_pubkey, packet)
    return {
        "src_id": opened["src_id"],
        "record": opened["record"],
        "plaintext": opened["plaintext"],
        "keys": SessionKeys(opened["initiator_key"], opened["recipient_key"]),
    }


__all__ = [
    "SessionKeys",
    "Handshake",
    "Packet",
    "MessagePacket",
    "WhoareyouPacket",
    "HandshakePacket",
    "Message",
    "PingMessage",
    "PongMessage",
    "FindnodeMessage",
    "NodesMessage",
    "TalkreqMessage",
    "TalkrespMessage",
    "RegtopicMessage",
    "RegconfirmationMessage",
    "TopicqueryMessage",
    "TopicnodesMessage",
    "Challenge",
    "log_distance",
    "bucket_index",
    "ecdh",
    "derive_keys",
    "id_sign",
    "id_verify",
    "decode_packet",
    "reencode_packet",
    "encrypt_message",
    "decrypt_message",
    "decode_message",
    "answers_request",
    "nodes_match",
    "findnode_result",
    "split_nodes",
    "talk_response",
    "LocalNode",
    "Randoms",
    "Session",
    "SentChallenge",
    "PendingRequest",
    "NodeState",
    "node_step",
    "node_send",
    "reencode_message",
    "make_whoareyou",
    "read_whoareyou",
    "seal_message",
    "open_message",
    "seal_handshake",
    "open_handshake",
    "Discv5Error",
]
