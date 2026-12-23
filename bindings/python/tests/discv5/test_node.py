"""The session states of two discv5 nodes, through a whole handshake."""

from ethlib.networking import discv5, enr
from ethlib.serialization import rlp
from raising import raises

# The steps come from "Sessions" in discovery/discv5/discv5-theory.md of ethereum/devp2p.
# No official vectors exist for a run of several packets, so the run is built here.
# Node A has the private key 1 and node B the private key 2.
# Their compressed public keys are those of the points G and 2G of secp256k1, from SEC 2 §2.4.1.

KEY_A = (1).to_bytes(32, "big")
KEY_B = (2).to_bytes(32, "big")
PUB_A = bytes.fromhex("0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798")
PUB_B = bytes.fromhex("02c6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee5")
RECORD_A = enr.make_record_v4(KEY_A, 1, rlp.encode([]))
RECORD_B = enr.make_record_v4(KEY_B, 1, rlp.encode([]))
ID_A = enr.node_id(RECORD_A)
ID_B = enr.node_id(RECORD_B)

IP_A = bytes([10, 0, 0, 1])
IP_A_MOVED = bytes([10, 0, 0, 3])
IP_B = bytes([10, 0, 0, 2])
PORT = 9000

# Node B answers every message with NODES, written here as an opaque plaintext.
NODES = bytes([4]) + rlp.encode([b"\x01", b"\x01", []])
FINDNODE = bytes([3]) + rlp.encode([b"\x01", [b"\x01\x00"]])
PING = bytes([1]) + rlp.encode([b"\x02", b"\x01"])

NODE_A = (KEY_A, ID_A, RECORD_A, 1, [(ID_B, PUB_B, 1)], None)
NODE_B = (KEY_B, ID_B, RECORD_B, 1, [(ID_A, PUB_A, 0)], NODES)
EMPTY: discv5.NodeState = ([], [], [])


def _randoms(n: int) -> tuple[bytes, bytes, bytes, bytes]:
    # Random values of one step, made distinct by n.
    return (bytes([n]) * 16, bytes([n]) * 8, bytes([n + 100]) * 16, (n + 7).to_bytes(32, "big"))


def _send(state: discv5.NodeState, plaintext: bytes, n: int) -> tuple[discv5.NodeState, bytes]:
    state, sent = discv5.node_send(
        NODE_A, _randoms(n), 0, state, ID_B, IP_B, PORT, bytes([0xAA]) * 16, plaintext
    )
    assert len(sent) == 1
    return state, sent[0]


def test_handshake_and_roaming() -> None:
    # 1. A sends FINDNODE in a packet that B cannot open: B sends WHOAREYOU and stores it.
    state_a, findnode = _send(EMPTY, FINDNODE, 1)
    state_b, (whoareyou,) = discv5.node_step(NODE_B, _randoms(2), 0, EMPTY, IP_A, PORT, findnode)
    assert len(state_b[1]) == 1

    # 2. A sends PING before it sees the challenge: B sends the same WHOAREYOU, not a new one.
    _, ping = _send(state_a, PING, 3)
    again, (whoareyou_again,) = discv5.node_step(NODE_B, _randoms(4), 0, state_b, IP_A, PORT, ping)
    assert whoareyou_again == whoareyou
    assert again == state_b

    # 3. A answers with a handshake packet, and B derives the keys and answers.
    state_a, (handshake,) = discv5.node_step(NODE_A, _randoms(5), 0, state_a, IP_B, PORT, whoareyou)
    state_b, (answer,) = discv5.node_step(NODE_B, _randoms(6), 0, state_b, IP_A, PORT, handshake)
    # Both nodes hold one session with the same two keys, and B's challenge is gone.
    ((_, _, _, a_init, a_recip, a_initiator, _, _),) = state_a[0]
    ((_, _, _, b_init, b_recip, b_initiator, _, _),) = state_b[0]
    assert (a_init, a_recip, a_initiator) == (b_init, b_recip, True)
    assert not b_initiator
    assert state_b[1] == []
    # A opens B's answer in the session, and settles its request.
    state_a, replies = discv5.node_step(NODE_A, _randoms(7), 0, state_a, IP_B, PORT, answer)
    assert replies == []
    assert state_a[2] == []

    # 4. A moves to another address and sends PING: B has no keys there, so it sends WHOAREYOU.
    _, ping = discv5.node_send(
        NODE_A, _randoms(8), 0, state_a, ID_B, IP_B, PORT, bytes([0xAA]) * 16, PING
    )
    moved_b, (challenge,) = discv5.node_step(
        NODE_B, _randoms(9), 0, state_b, IP_A_MOVED, PORT, ping[0]
    )
    # The new challenge is kept at the new endpoint, and the session at the old one is unchanged.
    assert moved_b[1] == [(ID_A, IP_A_MOVED, PORT, challenge, moved_b[1][0][4], 0)]
    assert moved_b[0] == state_b[0]


def test_unsolicited_whoareyou_is_ignored() -> None:
    # A WHOAREYOU that no request of A caused changes nothing and gets nothing.
    _, findnode = _send(EMPTY, FINDNODE, 1)
    _, (whoareyou,) = discv5.node_step(NODE_B, _randoms(2), 0, EMPTY, IP_A, PORT, findnode)
    assert discv5.node_step(NODE_A, _randoms(3), 0, EMPTY, IP_B, PORT, whoareyou) == (EMPTY, [])


def test_session_messages_use_counter_nonces() -> None:
    # Each message sealed in the session carries the counter in the first 4 bytes of its nonce.
    state_a, findnode = _send(EMPTY, FINDNODE, 1)
    _, (whoareyou,) = discv5.node_step(NODE_B, _randoms(2), 0, EMPTY, IP_A, PORT, findnode)
    state_a, _ = discv5.node_step(NODE_A, _randoms(3), 0, state_a, IP_B, PORT, whoareyou)
    counter = state_a[0][0][6]
    state_a, first = _send(state_a, PING, 4)
    state_a, second = _send(state_a, PING, 5)
    assert state_a[0][0][6] == counter + 2
    nonces = [discv5.decode_packet(ID_B, packet)["nonce"] for packet in (first, second)]
    assert [nonce[:4] for nonce in nonces] == [
        counter.to_bytes(4, "big"),
        (counter + 1).to_bytes(4, "big"),
    ]


def test_handshake_with_the_record_in_the_packet() -> None:
    # B has no record of A, so its WHOAREYOU holds 0 and A puts its record in the handshake.
    node_b = (KEY_B, ID_B, RECORD_B, 1, [], NODES)
    state_a, findnode = _send(EMPTY, FINDNODE, 1)
    state_b, (whoareyou,) = discv5.node_step(node_b, _randoms(2), 0, EMPTY, IP_A, PORT, findnode)
    state_a, (handshake,) = discv5.node_step(NODE_A, _randoms(3), 0, state_a, IP_B, PORT, whoareyou)
    state_b, (answer,) = discv5.node_step(node_b, _randoms(4), 0, state_b, IP_A, PORT, handshake)
    assert state_b[0][0][3:5] == state_a[0][0][3:5]


def test_handshake_sends_a_record_of_sequence_number_zero() -> None:
    # Handshake Message Packet in discv5-wire.md: "If enr-seq is zero, the record must be sent."
    # A's record has sequence number 0, and B has no record of A, so its WHOAREYOU holds 0.
    record_a = enr.make_record_v4(KEY_A, 0, rlp.encode([]))
    node_a = (KEY_A, ID_A, record_a, 0, [(ID_B, PUB_B, 1)], None)
    node_b = (KEY_B, ID_B, RECORD_B, 1, [], NODES)
    state_a, (findnode,) = discv5.node_send(
        node_a, _randoms(1), 0, EMPTY, ID_B, IP_B, PORT, bytes([0xAA]) * 16, FINDNODE
    )
    state_b, (whoareyou,) = discv5.node_step(node_b, _randoms(2), 0, EMPTY, IP_A, PORT, findnode)
    challenge = discv5.decode_packet(ID_A, whoareyou)
    assert challenge["flag"] == 1
    assert challenge["enr_seq"] == 0
    state_a, (handshake,) = discv5.node_step(node_a, _randoms(3), 0, state_a, IP_B, PORT, whoareyou)
    packet = discv5.decode_packet(ID_B, handshake)
    assert packet["flag"] == 2
    assert packet["record"] == record_a
    # B learns A's key from the record in the handshake, and both hold the same session keys.
    state_b, (_answer,) = discv5.node_step(node_b, _randoms(4), 0, state_b, IP_A, PORT, handshake)
    assert state_b[0][0][3:5] == state_a[0][0][3:5]


def _handshake_with_record(record: bytes) -> tuple[discv5.NodeState, bytes]:
    # B holds an older record of A (sequence number 0 below 1), so A's handshake carries `record`.
    node_a = (KEY_A, ID_A, record, 1, [(ID_B, PUB_B, 1)], None)
    state_a, findnode = _send(EMPTY, FINDNODE, 1)
    state_b, (whoareyou,) = discv5.node_step(NODE_B, _randoms(2), 0, EMPTY, IP_A, PORT, findnode)
    _, (handshake,) = discv5.node_step(node_a, _randoms(3), 0, state_a, IP_B, PORT, whoareyou)
    packet = discv5.decode_packet(ID_B, handshake)
    assert packet["flag"] == 2
    assert packet["record"] == record
    return state_b, handshake


def test_handshake_with_a_record_of_bad_signature_is_ignored() -> None:
    # Step 4 of "Sessions": if the packet contains a node record, B must first validate it.
    # A's record with a zero signature no longer verifies, though B holds a key of A.
    fields = rlp.decode(RECORD_A)
    state_b, handshake = _handshake_with_record(rlp.encode([bytes(64), *fields[1:]]))
    # B ignores the packet: no answer, no session, and the challenge stays for A.
    after, replies = discv5.node_step(NODE_B, _randoms(4), 0, state_b, IP_A, PORT, handshake)
    assert replies == []
    assert after == state_b


def test_handshake_with_the_record_of_another_node_is_ignored() -> None:
    # Not in step 4: the node ID of the record must be the source ID of the packet.
    # B's own record verifies, but its node ID is not A's.
    state_b, handshake = _handshake_with_record(RECORD_B)
    after, replies = discv5.node_step(NODE_B, _randoms(4), 0, state_b, IP_A, PORT, handshake)
    assert replies == []
    assert after == state_b


# A challenge lasts the handshake timeout of 1000 ms, and the stores of a node are bounded.
TIMEOUT = 1000
MAX_CHALLENGES = 1024
MAX_SESSIONS = 1024


def _challenge_at(now: int) -> tuple[discv5.NodeState, discv5.NodeState, bytes, bytes]:
    # A sends FINDNODE, and B sends WHOAREYOU at `now`; A answers with a handshake packet.
    state_a, findnode = _send(EMPTY, FINDNODE, 1)
    state_b, (whoareyou,) = discv5.node_step(NODE_B, _randoms(2), now, EMPTY, IP_A, PORT, findnode)
    _, (handshake,) = discv5.node_step(NODE_A, _randoms(3), now, state_a, IP_B, PORT, whoareyou)
    return state_a, state_b, whoareyou, handshake


def test_challenge_expires_after_the_timeout() -> None:
    state_a, state_b, whoareyou, handshake = _challenge_at(5000)
    # 1 ms before the timeout the challenge is pending: a message gets the same WHOAREYOU.
    _, ping = _send(state_a, PING, 4)
    assert discv5.node_step(NODE_B, _randoms(5), 5000 + TIMEOUT - 1, state_b, IP_A, PORT, ping) == (
        state_b,
        [whoareyou],
    )
    # At the timeout it has expired: the handshake packet is ignored.
    expired = 5000 + TIMEOUT
    assert discv5.node_step(NODE_B, _randoms(6), expired, state_b, IP_A, PORT, handshake) == (
        state_b,
        [],
    )
    # A message then gets a new challenge, sent at that time.
    renewed, (fresh,) = discv5.node_step(NODE_B, _randoms(7), expired, state_b, IP_A, PORT, ping)
    assert fresh != whoareyou
    assert [entry[5] for entry in renewed[1]] == [expired]


def _endpoint(i: int) -> bytes:
    return bytes([10, 1]) + i.to_bytes(2, "big")


def test_full_challenge_store_evicts_the_oldest() -> None:
    # MAX_CHALLENGES pending challenges at other endpoints; the one at endpoint 0 is the oldest.
    challenges = [
        (i.to_bytes(32, "big"), _endpoint(i), PORT, b"w", b"c", 100 + i)
        for i in range(MAX_CHALLENGES)
    ]
    _, findnode = _send(EMPTY, FINDNODE, 1)
    state, (_,) = discv5.node_step(
        NODE_B, _randoms(2), 500, ([], challenges, []), IP_A, PORT, findnode
    )
    # A's challenge takes the place of the oldest one, and the store stays full.
    kept = {(entry[0], entry[1]) for entry in state[1]}
    assert len(state[1]) == MAX_CHALLENGES
    assert (ID_A, IP_A) in kept
    assert (bytes(32), _endpoint(0)) not in kept


def test_forged_node_id_keeps_the_pending_challenge() -> None:
    # B has a pending challenge for A; a packet from A's endpoint with another node ID gets its own.
    state_a, state_b, whoareyou, handshake = _challenge_at(0)
    forged = discv5.node_send(
        (KEY_B, ID_B, RECORD_B, 1, [(ID_B, PUB_B, 1)], None),
        _randoms(8),
        0,
        EMPTY,
        ID_B,
        IP_B,
        PORT,
        bytes([0xAA]) * 16,
        PING,
    )[1][0]
    state_b, (other,) = discv5.node_step(NODE_B, _randoms(9), 10, state_b, IP_A, PORT, forged)
    assert other != whoareyou
    assert sorted(entry[0] for entry in state_b[1]) == sorted([ID_A, ID_B])
    # A's handshake still opens a session.
    after, _ = discv5.node_step(NODE_B, _randoms(10), 20, state_b, IP_A, PORT, handshake)
    assert [entry[0] for entry in after[0]] == [ID_A]


def test_state_with_two_entries_for_one_key_is_rejected() -> None:
    challenge = (ID_A, IP_A, PORT, b"w", b"c", 0)
    with raises(discv5.Discv5Error, "two challenges share a key") as error:
        discv5.node_step(NODE_B, _randoms(2), 0, ([], [challenge, challenge], []), IP_A, PORT, b"")
    assert error.value.code == 0


def test_session_cache_evicts_the_least_recently_used() -> None:
    # B holds MAX_SESSIONS sessions with other peers; the one used at time 7 is the oldest.
    sessions = [
        (i.to_bytes(32, "big"), bytes([10, 2, 0, 0]), PORT, bytes(16), bytes(16), False, 0, 8 + i)
        for i in range(MAX_SESSIONS)
    ]
    sessions[100] = sessions[100][:7] + (7,)
    state_a, findnode = _send(EMPTY, FINDNODE, 1)
    state_b, (whoareyou,) = discv5.node_step(
        NODE_B, _randoms(2), 10_000, (sessions, [], []), IP_A, PORT, findnode
    )
    _, (handshake,) = discv5.node_step(NODE_A, _randoms(3), 10_000, state_a, IP_B, PORT, whoareyou)
    state_b, _ = discv5.node_step(NODE_B, _randoms(4), 10_001, state_b, IP_A, PORT, handshake)
    # The cache stays full: the session with A replaces the least recently used one.
    peers = {entry[0] for entry in state_b[0]}
    assert len(state_b[0]) == MAX_SESSIONS
    assert ID_A in peers
    assert (100).to_bytes(32, "big") not in peers
