"""The multiaddrs of a node record, against EIP-778 and hand-built records."""

from ethlib.networking import enr
from ethlib.networking.libp2p import multiaddr
from ethlib.serialization import rlp
from libp2p.test_multiaddr import pack
from libp2p.test_peer_id_text import BASE58, big_base
from raising import raises

from .test_address import LOCALHOST, LOCALHOST6, OTHER_PORT, PORT, SIGNATURE
from .test_enr import PUBLIC_KEY, TEXT

# The first test reads the record of "Test Vectors" in EIP-778, which test_enr.py pins.
# It holds the IPv4 address 127.0.0.1, the UDP port 30303 and the secp256k1 key below.
#
# The peer ID of a secp256k1 key is in peer-ids/peer-ids.md of libp2p/specs.
# The pinned commit is 5f432e114507f910297e3c1093c0b9e0eed9a1f6.
# It is the identity multihash, code 0 and length 37, of the key protobuf.
# The protobuf is the key type 2 (08 02), then the 33 key bytes (12 21).
PEER_ID = bytes.fromhex("0025" + "08021221") + PUBLIC_KEY
PEER_ID_TEXT = big_base(PEER_ID, BASE58)

# The mapping of each port to a transport follows the ENR section of the consensus p2p interface.
# quic gives /udp/<port>/quic-v1 and tcp gives /tcp, the two libp2p transports.
# udp, the port of discv5, gives /udp, a discovery address.
#
# The beacon API keeps the two kinds apart, as p2p_addresses and discovery_addresses.
# The Transport section of the p2p interface prefers QUIC, so QUIC addresses come before TCP ones.


def rlp_record(pairs: list[tuple[bytes, bytes]]) -> bytes:
    """The RLP of a record with a placeholder signature and the sequence number 1."""
    return rlp.encode([SIGNATURE, b"\x01"] + [x for pair in pairs for x in pair])


def _record(entries: dict[bytes, bytes]) -> bytes:
    return rlp_record(sorted({b"id": b"v4", b"secp256k1": PUBLIC_KEY, **entries}.items()))


def texts(packed: list[bytes]) -> list[str]:
    """The text of each multiaddr."""
    return [multiaddr.to_text(m) for m in packed]


def test_eip_vector() -> None:
    expected = "/ip4/127.0.0.1/udp/30303/p2p/" + PEER_ID_TEXT
    result = enr.multiaddrs(enr.from_text(TEXT))
    assert result == enr.RecordMultiaddrs([], [pack(expected)])
    assert texts(result.discovery) == [expected]


def test_the_peer_id_text_is_legacy_base58() -> None:
    assert PEER_ID_TEXT.startswith("16Uiu2")


def test_every_port_of_both_addresses() -> None:
    record = _record(
        {
            b"ip": LOCALHOST,
            b"ip6": LOCALHOST6,
            b"tcp": PORT,
            b"udp": OTHER_PORT,
            b"quic": bytes.fromhex("2329"),
            b"quic6": bytes.fromhex("232a"),
        }
    )
    # QUIC, then TCP, for IPv4 then IPv6; the UDP ports are apart.
    # The IPv6 endpoint takes the tcp and udp ports, and its own quic6 port.
    peer = "/p2p/" + PEER_ID_TEXT
    libp2p = [
        "/ip4/127.0.0.1/udp/9001/quic-v1" + peer,
        "/ip6/::1/udp/9002/quic-v1" + peer,
        "/ip4/127.0.0.1/tcp/30303" + peer,
        "/ip6/::1/tcp/30303" + peer,
    ]
    discovery = ["/ip4/127.0.0.1/udp/9000" + peer, "/ip6/::1/udp/9000" + peer]
    result = enr.multiaddrs(record)
    assert texts(result.libp2p) == libp2p
    assert texts(result.discovery) == discovery
    assert result == enr.RecordMultiaddrs(
        [pack(text) for text in libp2p], [pack(text) for text in discovery]
    )


def test_the_ipv6_endpoint_does_not_take_the_quic_port() -> None:
    # No source states a fallback from quic6 to quic, as it does from tcp6 to tcp.
    record = _record({b"ip": LOCALHOST, b"ip6": LOCALHOST6, b"quic": PORT})
    result = enr.multiaddrs(record)
    assert texts(result.libp2p) == ["/ip4/127.0.0.1/udp/30303/quic-v1/p2p/" + PEER_ID_TEXT]
    assert result.discovery == []


def test_a_tcp6_port_is_the_port_of_the_ipv6_endpoint() -> None:
    record = _record({b"ip": LOCALHOST, b"ip6": LOCALHOST6, b"tcp": PORT, b"tcp6": OTHER_PORT})
    peer = "/p2p/" + PEER_ID_TEXT
    result = enr.multiaddrs(record)
    assert texts(result.libp2p) == ["/ip4/127.0.0.1/tcp/30303" + peer, "/ip6/::1/tcp/9000" + peer]
    assert result.discovery == []


def test_a_quic_port_without_tcp_is_a_libp2p_address() -> None:
    result = enr.multiaddrs(_record({b"ip": LOCALHOST, b"quic": PORT}))
    assert texts(result.libp2p) == ["/ip4/127.0.0.1/udp/30303/quic-v1/p2p/" + PEER_ID_TEXT]
    assert result.discovery == []


def test_an_ipv4_mapped_address_is_written_with_a_dotted_tail() -> None:
    mapped = bytes(10) + b"\xff\xff" + LOCALHOST
    result = enr.multiaddrs(_record({b"ip6": mapped, b"tcp6": PORT}))
    assert texts(result.libp2p) == ["/ip6/::ffff:127.0.0.1/tcp/30303/p2p/" + PEER_ID_TEXT]


def test_ports_without_an_address() -> None:
    assert enr.multiaddrs(_record({b"tcp": PORT, b"udp": PORT})) == enr.RecordMultiaddrs([], [])


def test_an_address_without_ports() -> None:
    assert enr.multiaddrs(_record({b"ip": LOCALHOST})) == enr.RecordMultiaddrs([], [])


def test_port_zero_is_the_empty_string() -> None:
    # No source excludes port 0, so EthLib keeps it.
    result = enr.multiaddrs(_record({b"ip": LOCALHOST, b"udp": b""}))
    assert texts(result.discovery) == ["/ip4/127.0.0.1/udp/0/p2p/" + PEER_ID_TEXT]


def test_a_record_without_a_key_is_rejected() -> None:
    pairs = [(b"id", b"v4"), (b"ip", LOCALHOST), (b"udp", PORT)]
    with raises(enr.EnrError, "secp256k1 value is not a valid compressed public key"):
        enr.multiaddrs(rlp_record(pairs))


def test_a_bad_address_is_rejected() -> None:
    with raises(enr.EnrError, "the 0x6970 entry is not an address of its size"):
        enr.multiaddrs(_record({b"ip": LOCALHOST[:3], b"udp": PORT}))
