"""Answers of discv5 against their requests, with records signed by test keys."""

from ethlib.networking import discv5, enr
from ethlib.serialization import rlp
from raising import raises

# The rules come from "Protocol Messages" of discovery/discv5/discv5-wire.md in ethereum/devp2p.
# No official vectors exist for them, so the messages are RLP built here.
# Each record is a "v4" record made by the library from a test key, with no other pair.
# A node ID is 32 bytes, and the logarithmic distance counts the bits of the XOR of two IDs.


def _int(n: int) -> bytes:
    # An RLP scalar: big-endian, with no leading zero byte.
    return n.to_bytes((n.bit_length() + 7) // 8, "big")


def _message(message_type: int, *fields: object) -> bytes:
    return bytes([message_type]) + rlp.encode(list(fields))


def _record(secret: int) -> bytes:
    return enr.make_record_v4(secret.to_bytes(32, "big"), 1, rlp.encode([]))


def _flip(node_id: bytes, bit: int) -> bytes:
    # The ID that differs from this one in one bit, counted from the lowest bit.
    return (int.from_bytes(node_id, "big") ^ (1 << bit)).to_bytes(32, "big")


RECORD = _record(1)
NODE_ID = enr.node_id(RECORD)
OTHER = _record(2)

PING = _message(1, b"\x01", _int(1))
PONG = _message(2, b"\x01", _int(1), bytes([127, 0, 0, 1]), _int(30303))
FINDNODE = _message(3, b"\x01", [_int(256)])
NODES = _message(4, b"\x01", _int(1), [])
TALKREQ = _message(5, b"\x02", b"xyz", b"hello")
TALKRESP = _message(6, b"\x02", b"")


def test_answer_types() -> None:
    assert discv5.answers_request(PING, PONG)
    assert discv5.answers_request(FINDNODE, NODES)
    assert discv5.answers_request(TALKREQ, TALKRESP)


def test_answer_of_another_request() -> None:
    assert not discv5.answers_request(PING, NODES)
    assert not discv5.answers_request(FINDNODE, TALKRESP)
    # A response is no request, so nothing answers it.
    assert not discv5.answers_request(PONG, PONG)


def test_request_id_is_mirrored() -> None:
    # A TALKRESP with request ID 0x02 does not answer a TALKREQ with request ID 0x01.
    assert not discv5.answers_request(_message(5, b"\x01", b"xyz", b""), TALKRESP)
    assert not discv5.answers_request(PING, _message(2, b"\x02", _int(1), bytes(4), _int(1)))


def test_unknown_protocol_gets_an_empty_response() -> None:
    # An unknown protocol "must" get a TALKRESP "containing empty response data".
    assert discv5.talk_response(TALKREQ) == TALKRESP
    assert discv5.answers_request(TALKREQ, discv5.talk_response(TALKREQ))


def test_talk_response_of_another_message() -> None:
    with raises(ValueError, "message is not a TALKREQ"):
        discv5.talk_response(PING)


def test_rejects_a_plaintext_that_is_no_message() -> None:
    with raises(ValueError, "invalid message: empty"):
        discv5.answers_request(b"", PONG)


def test_nodes_at_distance_256() -> None:
    # The recipient differs from the record in its first bit, so the distance is 256.
    recipient = _flip(NODE_ID, 255)
    assert discv5.nodes_match(recipient, [256], [RECORD])
    assert not discv5.nodes_match(recipient, [255], [RECORD])


def test_nodes_at_distance_2() -> None:
    # The recipient differs in the second lowest bit, so the distance is 2.
    recipient = _flip(NODE_ID, 1)
    assert discv5.nodes_match(recipient, [2], [RECORD])
    assert not discv5.nodes_match(recipient, [256], [RECORD])


def test_distance_zero_is_the_recipient_itself() -> None:
    assert discv5.nodes_match(NODE_ID, [0], [RECORD])
    assert not discv5.nodes_match(NODE_ID, [0], [RECORD, OTHER])


def test_every_record_must_match() -> None:
    other_distance = discv5.log_distance(NODE_ID, enr.node_id(OTHER))
    assert discv5.nodes_match(NODE_ID, [0, other_distance], [RECORD, OTHER])
    assert not discv5.nodes_match(NODE_ID, [other_distance], [RECORD, OTHER])
    assert discv5.nodes_match(NODE_ID, [256], [])


def test_a_record_that_does_not_verify() -> None:
    # The same record with a zero signature no longer verifies, so it never matches.
    fields = rlp.decode(RECORD)
    forged = rlp.encode([bytes(64), *fields[1:]])
    assert not discv5.nodes_match(NODE_ID, [0], [forged])


def test_rejects_bytes_that_are_no_rlp_item() -> None:
    with raises(ValueError, "record is not one RLP item"):
        discv5.nodes_match(NODE_ID, [0], [b"\xc1"])


# The FINDNODE result follows "FINDNODE Request" of discv5-wire.md.
# It relays only verified nodes, as "Table Maintenance In Practice" of discv5-theory.md asks.
# It holds the own record for distance 0, and 16 records at most.
# Each expected list is built here from those rules and from the order in which nodes are seen.


def _distance(a: bytes, b: bytes) -> int:
    # The logarithmic distance: the bit length of the XOR of the two IDs.
    return (int.from_bytes(a, "big") ^ int.from_bytes(b, "big")).bit_length()


def _entries_by_distance(count: int) -> dict[int, list[tuple[bytes, bytes, bool]]]:
    # Verified entries from test keys, grouped by distance from NODE_ID, 16 per bucket at most.
    groups: dict[int, list[tuple[bytes, bytes, bool]]] = {}
    secret = 2
    while sum(len(g) for g in groups.values()) < count:
        record = _record(secret)
        node_id = enr.node_id(record)
        group = groups.setdefault(_distance(NODE_ID, node_id), [])
        if len(group) < 16:
            group.append((node_id, record, True))
        secret += 1
    return groups


GROUPS = _entries_by_distance(24)
ENTRIES = [entry for group in GROUPS.values() for entry in group]


def test_findnode_distance_zero_gives_the_own_record() -> None:
    assert discv5.findnode_result(NODE_ID, RECORD, ENTRIES, [0]) == [RECORD]


def test_findnode_gives_the_verified_nodes_at_a_distance() -> None:
    for distance, group in GROUPS.items():
        result = discv5.findnode_result(NODE_ID, RECORD, ENTRIES, [distance])
        assert result == [record for _, record, _ in group]
        assert discv5.nodes_match(NODE_ID, [distance], result)


def test_findnode_skips_unverified_nodes() -> None:
    node_id, record, _ = ENTRIES[0]
    distance = _distance(NODE_ID, node_id)
    assert discv5.findnode_result(NODE_ID, RECORD, [(node_id, record, False)], [distance]) == []


def test_findnode_keeps_the_verified_nodes_among_unverified_ones() -> None:
    distance, group = next((d, g) for d, g in GROUPS.items() if len(g) >= 3)
    first, second, third = group[:3]
    entries = [first, (second[0], second[1], False), third]
    result = discv5.findnode_result(NODE_ID, RECORD, entries, [distance])
    assert result == [first[1], third[1]]


def test_findnode_leaves_out_the_own_id() -> None:
    assert discv5.findnode_result(NODE_ID, RECORD, [(NODE_ID, RECORD, True)], [0]) == [RECORD]
    assert discv5.findnode_result(NODE_ID, RECORD, [(NODE_ID, RECORD, True)], [1]) == []


def test_findnode_counts_a_repeated_distance_once() -> None:
    distance, group = next(iter(GROUPS.items()))
    result = discv5.findnode_result(NODE_ID, RECORD, ENTRIES, [distance, distance])
    assert result == [record for _, record, _ in group]


def test_findnode_follows_the_order_of_the_request() -> None:
    (d1, g1), (d2, g2) = list(GROUPS.items())[:2]
    records_1 = [record for _, record, _ in g1]
    records_2 = [record for _, record, _ in g2]
    result = discv5.findnode_result(NODE_ID, RECORD, ENTRIES, [d2, d1])
    assert result == (records_2 + records_1)[:16]


def test_findnode_keeps_16_records_with_the_own_record_first() -> None:
    distances = [0, *GROUPS]
    result = discv5.findnode_result(NODE_ID, RECORD, ENTRIES, distances)
    others = [record for group in GROUPS.values() for _, record, _ in group]
    assert result == [RECORD, *others[:15]]
    assert discv5.nodes_match(NODE_ID, distances, result)


def test_findnode_refuses_a_full_bucket() -> None:
    # Seventeen IDs that differ from NODE_ID in the top bit are all at distance 256.
    top = _flip(NODE_ID, 255)
    entries = [(_flip(top, bit), RECORD, True) for bit in range(17)]
    with raises(ValueError, "the bucket of a node is full"):
        discv5.findnode_result(NODE_ID, RECORD, entries, [256])


# NODES follows "NODES Response" of discv5-wire.md: `[request-id, total, [ENR, ...]]`.
# The number of records in a message is the caller's, so each expected message is built here.

SPLIT = [_record(secret) for secret in range(2, 7)]


def test_split_nodes_in_groups() -> None:
    # Five records, two in each message, need three messages, each with total 3.
    records = [rlp.decode(record) for record in SPLIT]
    assert discv5.split_nodes(b"\x07", SPLIT, 2) == [
        _message(4, b"\x07", _int(3), records[0:2]),
        _message(4, b"\x07", _int(3), records[2:4]),
        _message(4, b"\x07", _int(3), records[4:5]),
    ]


def test_split_nodes_in_full_groups() -> None:
    records = [rlp.decode(record) for record in SPLIT[:4]]
    assert discv5.split_nodes(b"\x07", SPLIT[:4], 2) == [
        _message(4, b"\x07", _int(2), records[0:2]),
        _message(4, b"\x07", _int(2), records[2:4]),
    ]


def test_split_nodes_in_one_message() -> None:
    records = [rlp.decode(record) for record in SPLIT]
    assert discv5.split_nodes(b"\x07", SPLIT, 16) == [_message(4, b"\x07", _int(1), records)]


def test_split_nodes_answers_an_empty_result() -> None:
    assert discv5.split_nodes(b"\x07", [], 3) == [_message(4, b"\x07", _int(1), [])]


def test_split_nodes_answers_the_findnode() -> None:
    findnode = _message(3, b"\x07", [_int(256)])
    for message in discv5.split_nodes(b"\x07", SPLIT, 2):
        # NODES has type 0x04 and mirrors the request ID of the FINDNODE.
        assert message[0] == 4
        assert rlp.decode(message[1:])[0] == b"\x07"
        assert discv5.answers_request(findnode, message)


def test_split_nodes_refuses_zero_records_per_message() -> None:
    with raises(ValueError, "a NODES message must hold at least one record"):
        discv5.split_nodes(b"\x07", SPLIT, 0)


def test_split_nodes_refuses_a_long_request_id() -> None:
    with raises(ValueError, "request ID has 9 bytes, more than 8"):
        discv5.split_nodes(bytes(9), SPLIT, 2)
