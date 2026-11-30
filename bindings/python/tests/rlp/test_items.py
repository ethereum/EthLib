"""The helpers that read a decoded item keep the item of their shape and reject the other."""

from ethlib.serialization import rlp
from raising import raises
from rlp_items import as_bytes, as_int, as_list

# c3 01 c1 02 is the list of the byte string 01 and the list of the byte string 02.
NESTED = bytes.fromhex("c301c102")


def test_as_list_keeps_the_list() -> None:
    # c2 01 02 is the list of the byte strings 01 and 02.
    item = rlp.decode(bytes.fromhex("c20102"))
    assert as_list(item) is item
    assert as_list(item) == [b"\x01", b"\x02"]


def test_as_list_follows_the_path() -> None:
    item = rlp.decode(NESTED)
    assert as_list(item, 1) == [b"\x02"]
    assert as_list(item, 1) is as_list(item)[1]


def test_as_list_rejects_a_byte_string() -> None:
    with raises(TypeError, "expected an RLP list, got the byte string b'\\x01'"):
        as_list(rlp.decode(bytes.fromhex("01")))


def test_as_list_rejects_a_byte_string_on_the_path() -> None:
    # The path steps into the byte string 01, which holds no item.
    with raises(TypeError, "expected an RLP list, got the byte string b'\\x01'"):
        as_list(rlp.decode(NESTED), 0, 0)


def test_as_bytes_keeps_the_byte_string() -> None:
    # 82 04 00 is the byte string 04 00.
    assert as_bytes(rlp.decode(bytes.fromhex("820400"))) == b"\x04\x00"


def test_as_bytes_follows_the_path() -> None:
    assert as_bytes(rlp.decode(NESTED), 1, 0) == b"\x02"


def test_as_bytes_rejects_a_list() -> None:
    with raises(TypeError, "expected an RLP byte string, got the list [b'\\x02']"):
        as_bytes(rlp.decode(NESTED), 1)


def test_as_int_reads_big_endian() -> None:
    # 82 04 00 is the byte string 04 00, so the integer 4 * 256 = 1024.
    assert as_int(rlp.decode(bytes.fromhex("820400"))) == 1024
    assert as_int(rlp.decode(NESTED), 1, 0) == 2
