"""SSZ against values whose bytes and roots are worked out by hand from the SSZ rules."""

import hashlib

import pytest

from ethlib.errors import SszError
from ethlib.serialization import ssz
from raising import raises

UINT16 = {"uint": 2}

# A container of two fixed fields, a: uint16 and b: uint16.
FIXED_PAIR = {"container": [["a", UINT16], ["b", UINT16]]}

# A container of a fixed field a: uint16 and a variable field b: List[uint16, 4].
MIXED_PAIR = {"container": [["a", UINT16], ["b", {"list": [UINT16, 4]}]]}

# A Vector[List[uint8, 4], 2], whose encoding starts with a table of two four-byte offsets.
VECTOR_OF_LISTS = {"vector": [{"list": [{"uint": 1}, 4]}, 2]}

# Each type, value and the bytes of the value.
CASES = [
    # A uint16 puts its low byte first.
    (UINT16, {"uint": 0x0102}, "0201"),
    # A boolean is one byte, 01 for true.
    ("bool", {"bool": True}, "01"),
    # The bits 1, 0, 1 of a Bitvector[3] fill one byte from its lowest bit: 0b101.
    ({"bitvector": 3}, {"bits": [True, False, True]}, "05"),
    # The bits 1, 0, 1 of a Bitlist[8] take a closing bit above them: 0b1101.
    ({"bitlist": 8}, {"bits": [True, False, True]}, "0d"),
    # Two fixed fields are written one after the other.
    (FIXED_PAIR, {"seq": [{"uint": 0x4567}, {"uint": 0x0123}]}, "67452301"),
    # A variable field leaves a four-byte offset among the fixed fields, and its body follows.
    # The fixed part holds two bytes for a and four for the offset, so the body starts at byte 6.
    (
        MIXED_PAIR,
        {"seq": [{"uint": 1}, {"seq": [{"uint": 2}, {"uint": 3}]}]},
        "01000600000002000300",
    ),
    # Opaque bytes of a fixed length are written as they are.
    ({"byte_vector": 2}, {"bytes": "0x0102"}, "0102"),
    # A variable field of opaque bytes takes an offset, like any variable field.
    # The body starts at byte 5, after the one byte of a and the four of the offset.
    (
        {"container": [["a", {"uint": 1}], ["b", {"byte_list": 4}]]},
        {"seq": [{"uint": 7}, {"bytes": "0xaabb"}]},
        "0705000000aabb",
    ),
    # A Vector[List[uint8, 4], 2] starts with a table of two offsets, so its first body is at 8.
    # Two empty lists both start and end there.
    (VECTOR_OF_LISTS, {"seq": [{"seq": []}, {"seq": []}]}, "0800000008000000"),
]


@pytest.mark.parametrize(("ssz_type", "value", "encoded"), CASES)
def test_serialize(ssz_type, value, encoded: str) -> None:
    assert ssz.serialize(ssz_type, value) == bytes.fromhex(encoded)


@pytest.mark.parametrize(("ssz_type", "value", "encoded"), CASES)
def test_deserialize(ssz_type, value, encoded: str) -> None:
    assert ssz.deserialize(ssz_type, bytes.fromhex(encoded)) == value


def test_bool_two_rejected() -> None:
    # A byte other than 00 and 01 is no boolean.
    with raises(ValueError, "input rejected: EthLib.Serialization.Ssz.Err.notABit 2"):
        ssz.deserialize("bool", b"\x02")


def test_bad_hex_rejected() -> None:
    with raises(ValueError, "value: bytes must be 0x and hex digits"):
        ssz.serialize({"byte_vector": 2}, {"bytes": "0xzz"})


@pytest.mark.parametrize(
    ("ssz_type", "fault"),
    [
        # SSZ defines unsigned integers of 1, 2, 4, 8, 16 and 32 bytes only.
        ({"uint": 3}, "uintWidth 3"),
        # SSZ allows no empty vector and no container without fields.
        ({"vector": [{"uint": 1}, 0]}, "vectorEmpty"),
        ({"container": []}, "containerEmpty"),
    ],
)
def test_illegal_type_rejected(ssz_type, fault: str) -> None:
    with raises(ValueError, "type rejected: EthLib.Serialization.Ssz.Err." + fault):
        ssz.deserialize(ssz_type, b"")


def test_error_class_is_reexported() -> None:
    # The SSZ module exports the class that the extension raises, not a parent of it.
    # The export check reads __all__, which the shared export tests skip for a plain import.
    assert "SszError" in ssz.__all__
    assert ssz.SszError is SszError


def test_unknown_type_rejected() -> None:
    # A type that names no SSZ type has code 0, which no SSZ error has.
    with raises(SszError, "type: unknown SSZ type float") as caught:
        ssz.serialize({"float": 4}, {"uint": 1})
    assert caught.value.code == 0


def _chunk(hex_bytes: str) -> bytes:
    """A 32-byte chunk: the given bytes, then zero bytes."""
    return bytes.fromhex(hex_bytes).ljust(32, b"\x00")


def _node(left: bytes, right: bytes) -> bytes:
    """The parent of two Merkle nodes, by the SHA-256 of hashlib."""
    return hashlib.sha256(left + right).digest()


ZERO = _chunk("")

UINT64 = {"uint": 8}


def _le64(*values: int) -> str:
    """The hex of each value as eight bytes, lowest byte first."""
    return "".join(value.to_bytes(8, "little").hex() for value in values)


# Each type, value and its root, built by hand from the Merkleization rules of SSZ.
ROOTS = [
    # A basic value is its bytes, padded to one chunk, with no hashing.
    (UINT16, {"uint": 0x0102}, _chunk("0201")),
    ("bool", {"bool": True}, _chunk("01")),
    # A container of two fields roots the two field roots as leaves.
    (
        FIXED_PAIR,
        {"seq": [{"uint": 0x4567}, {"uint": 0x0123}]},
        _node(_chunk("6745"), _chunk("2301")),
    ),
    # A List[uint16, 4] packs into one chunk, and mixes in its length 2.
    (
        {"list": [UINT16, 4]},
        {"seq": [{"uint": 2}, {"uint": 3}]},
        _node(_chunk("02000300"), _chunk("02")),
    ),
    # A Bitlist[8] packs its bits without the closing bit, and mixes in the bit count 3.
    ({"bitlist": 8}, {"bits": [True, False, True]}, _node(_chunk("05"), _chunk("03"))),
    # A ByteList[33] has room for two chunks, so even an empty one roots a tree of depth 1.
    ({"byte_list": 33}, {"bytes": "0x"}, _node(_node(ZERO, ZERO), ZERO)),
    # A Vector[uint16, 17] fills two chunks: sixteen elements, then one.
    (
        {"vector": [UINT16, 17]},
        {"seq": [{"uint": 1}] * 17},
        _node(_chunk("0100" * 16), _chunk("0100")),
    ),
    # A Vector[uint64, 9] of 1 to 9 fills two chunks with four elements each, and a third with 9.
    # Three chunks take a tree of four leaves, the last one zero.
    (
        {"vector": [UINT64, 9]},
        {"seq": [{"uint": n} for n in range(1, 10)]},
        _node(
            _node(_chunk(_le64(1, 2, 3, 4)), _chunk(_le64(5, 6, 7, 8))),
            _node(_chunk(_le64(9)), ZERO),
        ),
    ),
    # Only the ninth element differs, so only the partial chunk changes.
    (
        {"vector": [UINT64, 9]},
        {"seq": [{"uint": n} for n in (*range(1, 9), 10)]},
        _node(
            _node(_chunk(_le64(1, 2, 3, 4)), _chunk(_le64(5, 6, 7, 8))),
            _node(_chunk(_le64(10)), ZERO),
        ),
    ),
    # The variable field of a container is rooted by its own rule, length included.
    (
        MIXED_PAIR,
        {"seq": [{"uint": 1}, {"seq": [{"uint": 2}, {"uint": 3}]}]},
        _node(_chunk("0100"), _node(_chunk("02000300"), _chunk("02"))),
    ),
]


@pytest.mark.parametrize(("ssz_type", "value", "root"), ROOTS)
def test_hash_tree_root(ssz_type, value, root: bytes) -> None:
    assert ssz.hash_tree_root(ssz_type, value) == root


@pytest.mark.parametrize(
    ("ssz_type", "value", "fault"),
    [
        # A ByteList[1] holds at most one byte.
        ({"byte_list": 1}, {"bytes": "0xaabb"}, "overLimit 1 2"),
        # A List[uint16, 4] holds at most four elements.
        ({"list": [UINT16, 4]}, {"seq": [{"uint": 1}] * 5}, "overLimit 4 5"),
        # A Bitvector[3] holds exactly three bits.
        ({"bitvector": 3}, {"bits": [True]}, "scope 3 1"),
        # Bytes are no unsigned integer.
        (UINT16, {"bytes": "0x0000"}, "typeMismatch"),
    ],
)
def test_hash_tree_root_rejects_value(ssz_type, value, fault: str) -> None:
    with raises(SszError, "value rejected: EthLib.Serialization.Ssz.Err." + fault):
        ssz.hash_tree_root(ssz_type, value)


# A List[List[uint16, 4], 4], whose encoding starts with a table of four-byte offsets.
NESTED_LIST = {"list": [{"list": [UINT16, 4]}, 4]}


@pytest.mark.parametrize(
    ("ssz_type", "encoded", "fault"),
    [
        # A first offset of 0 would give a count of 0 and drop the 4 bytes.
        # The case comes from Etheorem, whose decoder accepted it (etheorem#81).
        (NESTED_LIST, "00000000", "offsetBelowTable 0"),
        # A first offset of 2 points inside its own four-byte entry.
        (NESTED_LIST, "02000000", "offsetBelowTable 2"),
        # A first offset of 6 is no whole number of four-byte entries.
        (NESTED_LIST, "0600000000000000", "offsetUnaligned 6"),
        # A first offset of 12 lies past the 8 bytes of the encoding.
        (NESTED_LIST, "0c00000000000000", "offsetPastScope 12 8"),
        # The second body would start at 4, before the first one at 8.
        (NESTED_LIST, "0800000004000000", "offsetUnordered 8 4"),
        # A vector of one variable-size element has a table of 4 bytes, so its first offset is 4.
        # An offset of 0 points back into the table.
        # The case comes from Etheorem, whose decoder accepted it (etheorem#81).
        ({"vector": [{"list": [{"uint": 1}, 4]}, 1]}, "00000000", "firstOffset 4 0"),
        # The table of two offsets ends at 8, and a first offset of 4 points inside it.
        (VECTOR_OF_LISTS, "0400000008000000", "firstOffset 8 4"),
        # The byte 0x09 of a Bitvector[3] sets bit 3, above the three declared bits.
        ({"bitvector": 3}, "09", "paddingBits 9"),
    ],
)
def test_deserialize_rejects_input(ssz_type, encoded: str, fault: str) -> None:
    with raises(SszError, "input rejected: EthLib.Serialization.Ssz.Err." + fault):
        ssz.deserialize(ssz_type, bytes.fromhex(encoded))


def test_hash_tree_root_rejects_type() -> None:
    # The root checks the type before it reads the value.
    with raises(SszError, "type rejected: EthLib.Serialization.Ssz.Err.uintWidth 3"):
        ssz.hash_tree_root({"uint": 3}, {"uint": 0})


def test_bytes_cross_as_hex() -> None:
    # A bytes value crosses as 0x and hex, the form that a str in the value gives.
    assert ssz.serialize({"byte_list": 4}, {"bytes": b"ab"}) == b"ab"
    assert ssz.serialize({"byte_list": 4}, {"bytes": "0x6162"}) == b"ab"


def test_deserialize_returns_a_dict() -> None:
    assert ssz.deserialize({"uint": 2}, b"\x02\x01") == {"uint": 258}


def test_type_of_another_form() -> None:
    with raises(SszError, "type: expected an object with one key") as info:
        # A wrong type on purpose: the test asserts the runtime rejection.
        ssz.serialize(5, {"uint": 1})  # ty: ignore[invalid-argument-type]
    assert info.value.code == 0


def test_data_of_another_form() -> None:
    with raises(SszError, "expected bytes") as info:
        # A wrong type on purpose: the test asserts the runtime rejection.
        ssz.deserialize("bool", "01")  # ty: ignore[invalid-argument-type]
    assert info.value.code == 0


def test_nesting_bound_of_the_converter() -> None:
    # The converter reads at most 64 levels below an argument.
    # A vector type takes two levels for each of its own, and a value one more than its type.
    def vector(depth: int) -> str | dict[str, object]:
        return "bool" if depth == 0 else {"vector": [vector(depth - 1), 1]}

    def value(depth: int) -> dict[str, object]:
        return {"bool": True} if depth == 0 else {"seq": [value(depth - 1)]}

    def container(depth: int) -> str | dict[str, object]:
        return "bool" if depth == 0 else {"container": [["a", container(depth - 1)]]}

    message = "cannot pass a value nested deeper than 64 to Lean"
    assert ssz.serialize(vector(31), value(31)) == b"\x01"
    with raises(ValueError, message):
        ssz.serialize(vector(31), value(32))
    assert ssz.deserialize(vector(32), b"\x01") == value(32)
    with raises(ValueError, message):
        ssz.deserialize(vector(33), b"\x01")
    assert ssz.deserialize(container(21), b"\x01") == value(21)
    with raises(ValueError, message):
        ssz.deserialize(container(22), b"\x01")
