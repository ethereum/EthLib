"""discv5 messages against the test vectors of the discv5 wire protocol, and hand-built ones."""

import pytest

from ethlib.networking import discv5
from raising import raises
from records import conforms

# The test vectors of the discv5 wire protocol.
#
# File: discovery/discv5/discv5-wire-test-vectors.md
# Repository: ethereum/devp2p
# Commit: 9a2eb4d5b9f652063eb28e55753fb877a311e07d

H = bytes.fromhex


def _rlp_bytes(data: bytes) -> bytes:
    # The byte strings here are short, so a one-byte prefix suffices.
    if len(data) == 1 and data[0] < 0x80:
        return data
    assert len(data) < 56
    return bytes([0x80 + len(data)]) + data


def _rlp_list(payload: bytes) -> bytes:
    assert len(payload) < 56
    return bytes([0xC0 + len(payload)]) + payload


def _scalar(n: int) -> bytes:
    return _rlp_bytes(n.to_bytes((n.bit_length() + 7) // 8, "big"))


def _message(message_type: int, *fields: bytes) -> bytes:
    return bytes([message_type]) + _rlp_list(b"".join(fields))


def test_ping_of_the_packet_vector():
    # The ping of the message packet vector: request ID 0x00000001, ENR sequence number 2.
    m = discv5.decode_message(H("01c684000000010" + "2"))
    assert m == {"type": 1, "request_id": H("00000001"), "enr_seq": 2}


def test_ping_of_the_gcm_vector():
    # The plaintext of the AES-GCM vector: a ping with request ID 0x01 and sequence number 1.
    m = discv5.decode_message(H("01c20101"))
    assert m == {"type": 1, "request_id": H("01"), "enr_seq": 1}


PONG = _message(2, _rlp_bytes(H("01")), _scalar(5), _rlp_bytes(H("7f000001")), _scalar(30303))
FINDNODE = _message(3, _rlp_bytes(H("02")), _rlp_list(_scalar(0) + _scalar(255) + _scalar(256)))
NODES = _message(4, _rlp_bytes(H("03")), _scalar(1), _rlp_list(b""))
TALKREQ = _message(5, _rlp_bytes(H("04")), _rlp_bytes(b"eth"), _rlp_bytes(b"hello"))
TALKRESP = _message(6, _rlp_bytes(H("05")), _rlp_bytes(b""))
# A toy record: the list [sig, seq 1].
RECORD = _rlp_list(_rlp_bytes(b"sig") + _scalar(1))
TOPIC = _rlp_bytes(bytes(32))
TICKET = _rlp_bytes(b"ticket")
REGTOPIC = _message(7, _rlp_bytes(H("06")), TOPIC, RECORD, TICKET, _rlp_list(_scalar(1)))
REGCONFIRMATION = _message(8, _rlp_bytes(H("07")), _scalar(1), TICKET, _scalar(5))
TOPICQUERY = _message(9, _rlp_bytes(H("08")), TOPIC, _rlp_list(_scalar(1)))
TOPICNODES = _message(10, _rlp_bytes(H("09")), _scalar(1), _rlp_list(RECORD))


@pytest.mark.parametrize("plaintext", [PONG, FINDNODE, NODES, TALKREQ, TALKRESP])
def test_reencode(plaintext):
    assert discv5.reencode_message(plaintext) == plaintext


@pytest.mark.parametrize(
    ("plaintext", "record"),
    [
        pytest.param(H("01c20101"), discv5.PingMessage, id="ping"),
        pytest.param(PONG, discv5.PongMessage, id="pong"),
        pytest.param(FINDNODE, discv5.FindnodeMessage, id="findnode"),
        pytest.param(NODES, discv5.NodesMessage, id="nodes"),
        pytest.param(TALKREQ, discv5.TalkreqMessage, id="talkreq"),
        pytest.param(TALKRESP, discv5.TalkrespMessage, id="talkresp"),
        pytest.param(REGTOPIC, discv5.RegtopicMessage, id="regtopic"),
        pytest.param(REGCONFIRMATION, discv5.RegconfirmationMessage, id="regconfirmation"),
        pytest.param(TOPICQUERY, discv5.TopicqueryMessage, id="topicquery"),
        pytest.param(TOPICNODES, discv5.TopicnodesMessage, id="topicnodes"),
    ],
)
def test_message_has_the_keys_and_types_of_its_record(plaintext: bytes, record: type) -> None:
    assert conforms(discv5.decode_message(plaintext), record)


@pytest.mark.parametrize(
    ("plaintext", "message"),
    [
        pytest.param(
            REGTOPIC,
            {
                "type": 7,
                "request_id": H("06"),
                "topic": bytes(32),
                "record": RECORD,
                "ticket": b"ticket",
                "distances": [1],
            },
            id="regtopic",
        ),
        pytest.param(
            REGCONFIRMATION,
            {"type": 8, "request_id": H("07"), "total": 1, "ticket": b"ticket", "wait_time": 5},
            id="regconfirmation",
        ),
        pytest.param(
            TOPICQUERY,
            {"type": 9, "request_id": H("08"), "topic": bytes(32), "distances": [1]},
            id="topicquery",
        ),
        pytest.param(
            TOPICNODES,
            {"type": 10, "request_id": H("09"), "total": 1, "records": [RECORD]},
            id="topicnodes",
        ),
    ],
)
def test_topic_message_fields(plaintext: bytes, message: discv5.Message) -> None:
    assert discv5.decode_message(plaintext) == message


def test_pong_fields():
    m = discv5.decode_message(PONG)
    assert m["type"] == 2
    assert (m["recipient_ip"], m["recipient_port"]) == (H("7f000001"), 30303)


def test_findnode_distances():
    m = discv5.decode_message(FINDNODE)
    assert m["type"] == 3
    assert m["distances"] == [0, 255, 256]


def test_nodes_with_one_record():
    # A record stays its RLP bytes; this one is the list [sig, seq 1] of a toy record.
    record = _rlp_list(_rlp_bytes(b"sig") + _scalar(1))
    m = discv5.decode_message(_message(4, _rlp_bytes(H("03")), _scalar(1), _rlp_list(record)))
    assert m["type"] == 4
    assert m["records"] == [record]


def test_empty():
    with raises(discv5.Discv5Error, "invalid message: empty") as error:
        discv5.decode_message(b"")
    assert error.value.code == 101


def test_error_code_of_a_range_check():
    with raises(
        discv5.Discv5Error, "invalid message: type 1 has a size or a distance out of range"
    ) as error:
        discv5.decode_message(_message(1, _rlp_bytes(bytes(9)), _scalar(1)))
    assert error.value.code == 105


def test_unknown_type():
    with raises(discv5.Discv5Error, "invalid message: unknown type 11") as error:
        discv5.decode_message(_message(11, _rlp_bytes(H("01"))))
    assert error.value.code == 102


def test_field_of_the_wrong_form():
    # A port of 65536 is not below 2^16.
    ip = _rlp_bytes(H("7f000001"))
    plaintext = _message(2, _rlp_bytes(H("01")), _scalar(5), ip, _scalar(65536))
    with raises(
        discv5.Discv5Error, "invalid message: not one RLP list, or a field of the wrong form"
    ) as error:
        discv5.decode_message(plaintext)
    assert error.value.code == 103


def test_wrong_field_count():
    with raises(discv5.Discv5Error, "invalid message: type 1 with 1 fields") as error:
        discv5.decode_message(_message(1, _rlp_bytes(H("01"))))
    assert error.value.code == 104


def test_request_id_of_nine_bytes():
    with raises(ValueError, "invalid message: type 1 has a size or a distance out of range"):
        discv5.decode_message(_message(1, _rlp_bytes(bytes(9)), _scalar(1)))


def test_distance_257():
    with raises(ValueError, "invalid message: type 3 has a size or a distance out of range"):
        discv5.decode_message(_message(3, _rlp_bytes(H("01")), _rlp_list(_scalar(257))))


def test_pong_address_of_five_bytes():
    plaintext = _message(2, _rlp_bytes(H("01")), _scalar(5), _rlp_bytes(bytes(5)), _scalar(1))
    with raises(ValueError, "invalid message: type 2 has a size or a distance out of range"):
        discv5.decode_message(plaintext)


def test_topic_distance_zero():
    # A distance from a topic is a positive integer.
    plaintext = _message(9, _rlp_bytes(H("01")), _rlp_bytes(bytes(32)), _rlp_list(_scalar(0)))
    with raises(ValueError, "invalid message: type 9 has a size or a distance out of range"):
        discv5.decode_message(plaintext)
