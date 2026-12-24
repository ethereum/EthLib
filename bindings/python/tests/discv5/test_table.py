"""The k-bucket of a node ID in a discv5 node table."""

from ethlib.networking import discv5
from raising import raises

# The rule comes from "Node Table" of discovery/discv5/discv5-theory.md in ethereum/devp2p.
# Bucket i holds the nodes at logarithmic distance i + 1, the bit length of the XOR of the IDs.
# No official vectors exist, so each expected index is the position of the highest differing bit.

SELF = bytes(range(32))


def _flip(node_id: bytes, bit: int) -> bytes:
    # The ID that differs from this one in one bit, counted from the lowest bit.
    return (int.from_bytes(node_id, "big") ^ (1 << bit)).to_bytes(32, "big")


def test_own_id_has_no_bucket() -> None:
    assert discv5.bucket_index(SELF, SELF) is None


def test_highest_differing_bit_gives_the_bucket() -> None:
    assert discv5.bucket_index(SELF, _flip(SELF, 0)) == 0
    assert discv5.bucket_index(SELF, _flip(SELF, 1)) == 1
    assert discv5.bucket_index(SELF, _flip(SELF, 255)) == 255


def test_lower_bits_do_not_change_the_bucket() -> None:
    # Bits 7 and 3 differ, so the XOR is 0x88, 8 bits long, and the bucket is 7.
    assert discv5.bucket_index(SELF, _flip(_flip(SELF, 7), 3)) == 7


def test_bucket_is_one_below_the_logarithmic_distance() -> None:
    other = bytes(31) + b"\x01"
    # The XOR is 0x00 0x01 0x02 ..., whose highest bit is bit 240.
    assert discv5.bucket_index(SELF, other) == 240
    assert discv5.log_distance(SELF, other) == 241
    assert discv5.bucket_index(other, SELF) == discv5.bucket_index(SELF, other)


def test_rejects_a_short_id() -> None:
    with raises(ValueError, "node ID has 31 bytes, not 32"):
        discv5.bucket_index(SELF[:31], SELF)
