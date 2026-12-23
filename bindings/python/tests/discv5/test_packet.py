"""discv5 packets against the test vectors of the discv5 wire protocol."""

import pytest

from ethlib.networking import discv5, enr
from raising import raises
from records import conforms

# The test vectors of the discv5 wire protocol.
#
# File: discovery/discv5/discv5-wire-test-vectors.md
# Repository: ethereum/devp2p
# Commit: 9a2eb4d5b9f652063eb28e55753fb877a311e07d

H = bytes.fromhex

SRC_ID = H("aaaa8419e9f49d0083561b48287df592939a8d19947d8c0ef88f2a4856a69fbb")
DEST_ID = H("bbbb9d047f0488c0b5a93c1c3f2d8bafc7c8ff337024a55434a0d0555de64db9")
NONCE = H("ffffffffffffffffffffffff")

# The ping message: type 0x01, then the RLP list [req-id 0x00000001, enr-seq].
PING_ENR_SEQ_2 = H("01c684000000010" + "2")
PING_ENR_SEQ_1 = H("01c684000000010" + "1")

PING_PACKET = H(
    "00000000000000000000000000000000088b3d4342774649325f313964a39e55"
    "ea96c005ad52be8c7560413a7008f16c9e6d2f43bbea8814a546b7409ce783d3"
    "4c4f53245d08dab84102ed931f66d1492acb308fa1c6715b9d139b81acbdcc"
)

WHOAREYOU_PACKET = H(
    "00000000000000000000000000000000088b3d434277464933a1ccc59f5967ad"
    "1d6035f15e528627dde75cd68292f9e6c27d6b66c8100a873fcbaed4e16b8d"
)

HANDSHAKE_PACKET = H(
    "00000000000000000000000000000000088b3d4342774649305f313964a39e55"
    "ea96c005ad521d8c7560413a7008f16c9e6d2f43bbea8814a546b7409ce783d3"
    "4c4f53245d08da4bb252012b2cba3f4f374a90a75cff91f142fa9be3e0a5f3ef"
    "268ccb9065aeecfd67a999e7fdc137e062b2ec4a0eb92947f0d9a74bfbf44dfb"
    "a776b21301f8b65efd5796706adff216ab862a9186875f9494150c4ae06fa4d1"
    "f0396c93f215fa4ef524f1eadf5f0f4126b79336671cbcf7a885b1f8bd2a5d83"
    "9cf8"
)

HANDSHAKE_ENR_PACKET = H(
    "00000000000000000000000000000000088b3d4342774649305f313964a39e55"
    "ea96c005ad539c8c7560413a7008f16c9e6d2f43bbea8814a546b7409ce783d3"
    "4c4f53245d08da4bb23698868350aaad22e3ab8dd034f548a1c43cd246be9856"
    "2fafa0a1fa86d8e7a3b95ae78cc2b988ded6a5b59eb83ad58097252188b902b2"
    "1481e30e5e285f19735796706adff216ab862a9186875f9494150c4ae06fa4d1"
    "f0396c93f215fa4ef524e0ed04c3c21e39b1868e1ca8105e585ec17315e755e6"
    "cfc4dd6cb7fd8e1a1f55e49b4b5eb024221482105346f3c82b15fdaae36a3bb1"
    "2a494683b4a3c7f2ae41306252fed84785e2bbff3b022812d0882f06978df84a"
    "80d443972213342d04b9048fc3b1d5fcb1df0f822152eced6da4d3f6df27e70e"
    "4539717307a0208cd208d65093ccab5aa596a34d7511401987662d8cf62b1394"
    "71"
)

EPHEMERAL_PUBKEY = H("039a003ba6517b473fa0cd74aefe99dadfdb34627f90fec6362df85803908f53a5")

ALL_PACKETS = [PING_PACKET, WHOAREYOU_PACKET, HANDSHAKE_PACKET, HANDSHAKE_ENR_PACKET]


def test_ping_packet():
    p = discv5.decode_packet(DEST_ID, PING_PACKET)
    assert conforms(p, discv5.MessagePacket)
    assert p["flag"] == 0
    assert (p["src_id"], p["nonce"]) == (SRC_ID, NONCE)
    assert p["masking_iv"] == bytes(16)
    plaintext = discv5.decrypt_message(bytes(16), NONCE, p["message"], p["message_ad"])
    assert plaintext == PING_ENR_SEQ_2


def test_whoareyou_packet():
    p = discv5.decode_packet(DEST_ID, WHOAREYOU_PACKET)
    assert conforms(p, discv5.WhoareyouPacket)
    assert p["flag"] == 1
    assert p["nonce"] == H("0102030405060708090a0b0c")
    assert p["id_nonce"] == H("0102030405060708090a0b0c0d0e0f10")
    assert p["enr_seq"] == 0
    assert p["message"] == b""
    # The challenge data of the vector is the masking IV, then the unmasked header.
    challenge_data = H(
        "000000000000000000000000000000006469736376350001010102030405060708090a0b0c"
        "00180102030405060708090a0b0c0d0e0f100000000000000000"
    )
    assert p["message_ad"] == challenge_data


def test_handshake_packet():
    p = discv5.decode_packet(DEST_ID, HANDSHAKE_PACKET)
    assert conforms(p, discv5.HandshakePacket)
    assert p["flag"] == 2
    assert (p["src_id"], p["nonce"]) == (SRC_ID, NONCE)
    assert len(p["id_signature"]) == 64
    assert p["ephemeral_pubkey"] == EPHEMERAL_PUBKEY
    assert p["record"] == b""
    read_key = H("4f9fac6de7567d1e3b1241dffe90f662")
    plaintext = discv5.decrypt_message(read_key, NONCE, p["message"], p["message_ad"])
    assert plaintext == PING_ENR_SEQ_1


def test_handshake_packet_with_enr():
    p = discv5.decode_packet(DEST_ID, HANDSHAKE_ENR_PACKET)
    assert p["flag"] == 2
    assert p["src_id"] == SRC_ID
    assert p["ephemeral_pubkey"] == EPHEMERAL_PUBKEY
    # The record is node A's: it verifies, and its node ID is `src-id`.
    # Its sequence number is 1, the `enr-seq` of the PING it carries.
    assert enr.verify_v4(p["record"])
    assert enr.seq(p["record"]) == 1
    assert enr.node_id(p["record"]) == SRC_ID
    read_key = H("53b1c075f41876423154e157470c2f48")
    plaintext = discv5.decrypt_message(read_key, NONCE, p["message"], p["message_ad"])
    assert plaintext == PING_ENR_SEQ_1


@pytest.mark.parametrize("packet", ALL_PACKETS)
def test_reencode(packet):
    assert discv5.reencode_packet(DEST_ID, packet) == packet


def test_aes_gcm_vector():
    key = H("9f2d77db7004bf8a1a85107ac686990b")
    nonce = H("27b5af763c446acd2749fe8e")
    plaintext = H("01c20101")
    ad = H("93a7400fa0d6a694ebc24d5cf570f65d04215b6ac00757875e3f3a5f42107903")
    message = H("a5d12a2d94b8ccb3ba55558229867dc13bfa3648")
    assert discv5.encrypt_message(key, nonce, plaintext, ad) == message
    assert discv5.decrypt_message(key, nonce, message, ad) == plaintext


def test_changed_tag_fails():
    p = discv5.decode_packet(DEST_ID, PING_PACKET)
    message = p["message"][:-1] + bytes([p["message"][-1] ^ 1])
    with raises(ValueError, "message does not authenticate"):
        discv5.decrypt_message(bytes(16), NONCE, message, p["message_ad"])


def test_wrong_destination():
    # Under another destination ID, the header unmasks to bytes without "discv5".
    message = "invalid packet: EthLib.Networking.Discv5.PacketError.protocolId "
    with raises(ValueError, message + "[23, 216, 229, 47, 233, 114, 184, 149]"):
        discv5.decode_packet(SRC_ID, PING_PACKET)


def test_packet_too_short():
    with raises(ValueError, "invalid packet: EthLib.Networking.Discv5.PacketError.size 62"):
        discv5.decode_packet(DEST_ID, PING_PACKET[:62])


def test_packet_too_long():
    with raises(ValueError, "invalid packet: EthLib.Networking.Discv5.PacketError.size 1281"):
        discv5.decode_packet(DEST_ID, PING_PACKET + bytes(1281 - len(PING_PACKET)))


def test_whoareyou_with_a_message():
    # A WHOAREYOU packet carries no message, so one more byte is rejected.
    with raises(
        ValueError, "invalid packet: EthLib.Networking.Discv5.PacketError.whoareyouMessage 1"
    ):
        discv5.decode_packet(DEST_ID, WHOAREYOU_PACKET + b"\x00")


# Two ping packets whose masking IV has its low 64 bits near 2^64 - 1.
# The masked header is 55 bytes, so AES-CTR runs its counter over four blocks from the IV.
# The whole 128-bit block is the counter (NIST SP 800-38A, standard increment), so it carries.
# The packets come from AES-CTR and AES-GCM of the `cryptography` package 46.0.3.
# They mask the header of the ping packet above, and seal its message under the zero key.
CARRY_PACKETS = [
    # The counter carries at the second block.
    pytest.param(
        H(
            "0102030405060708ffffffffffffffffd52ce0634032db6c750110b81d63e5cd"
            "123d9d70555741e65d4bb1c3c7d64cc13c9e8a21ff7807436479e3080df7bacc"
            "f295fa730f0359b84102ed931f66d146f07bbc437fac97f9bb6988caf0f1a0"
        ),
        id="carry-at-block-2",
    ),
    # The counter carries at the third block.
    pytest.param(
        H(
            "0102030405060708fffffffffffffffe418b7ad5533315db9a2deb3b1609da74"
            "4eba6cffc907fbc7df7af6ae16011ab1bbd92aa7d7a2f3df6d42b1be4ec742ba"
            "e5af8a5f24122eb84102ed931f66d17f617a4087ec6f6ca596166dcdc21dbf"
        ),
        id="carry-at-block-3",
    ),
]


@pytest.mark.parametrize("packet", CARRY_PACKETS)
def test_masking_counter_carry_decodes(packet: bytes) -> None:
    """The header unmasks under the 128-bit counter, and the message opens."""
    p = discv5.decode_packet(DEST_ID, packet)
    assert conforms(p, discv5.MessagePacket)
    assert p["flag"] == 0
    assert (p["src_id"], p["nonce"]) == (SRC_ID, NONCE)
    assert p["masking_iv"] == packet[:16]
    assert discv5.open_message(bytes(16), SRC_ID, DEST_ID, packet) == PING_ENR_SEQ_2


@pytest.mark.parametrize("packet", CARRY_PACKETS)
def test_masking_counter_carry_seals(packet: bytes) -> None:
    """The encoder masks the header under the 128-bit counter."""
    sealed = discv5.seal_message(bytes(16), SRC_ID, DEST_ID, packet[:16], NONCE, PING_ENR_SEQ_2)
    assert sealed == packet
