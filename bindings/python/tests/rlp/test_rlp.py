"""RLP against ethereum/tests and ethereum/ethereum-rlp, and the typed decoders by hand."""

from pathlib import Path
from typing import TYPE_CHECKING

import pytest

from ethlib import JsonValue
from ethlib.serialization import rlp
from json_values import as_object, as_str, load
from raising import raises

# `vectors/README.md` gives the origin of the JSON files and their licence.

_VECTORS = Path(__file__).resolve().parent / "vectors"
_VALID = as_object(load(_VECTORS / "rlptest.json"))
_INVALID = as_object(load(_VECTORS / "invalidRLPTest.json"))


def _scalar(n: int) -> bytes:
    # A scalar is its bytes in base 256 with no leading zero byte, so 0 is the empty string.
    return n.to_bytes((n.bit_length() + 7) // 8, "big")


def _item(value: JsonValue) -> rlp.Item:
    """The item of an input, read as `docs/test_types/rlp_tests.rst` of ethereum/tests says.

    A list is a list, a number is a scalar, and a string is its bytes.
    A string that starts with `#` is a decimal number, so it is a scalar too.
    """
    if isinstance(value, list):
        return [_item(x) for x in value]
    if isinstance(value, int):
        return _scalar(value)
    text = as_str(value)
    if text.startswith("#"):
        return _scalar(int(text[1:]))
    # No input of the file starts with `0x`, the other form that the document allows.
    assert not text.startswith("0x")
    return text.encode("ascii")


def _bytes(hex_string: str) -> bytes:
    return bytes.fromhex(hex_string.removeprefix("0x"))


@pytest.mark.parametrize("name", list(_VALID))
def test_valid_case(name: str) -> None:
    case = as_object(_VALID, name)
    item = _item(case["in"])
    out = _bytes(as_str(case, "out"))
    assert rlp.encode(item) == out
    assert rlp.decode(out) == item


_RANDOM = as_object(load(_VECTORS / "example.json"))

# The item of each case of `RandomRLPTests`, read by hand from its bytes.
# c7 opens a list of 7 bytes: c0 is [], c1 c0 is [[]], and c3 c0 c1 c0 is [[], [[]]].
_RANDOM_ITEMS = {"listsoflists2": [[], [[]], [[], [[]]]]}


def test_every_random_case_has_an_item() -> None:
    assert set(_RANDOM_ITEMS) == set(_RANDOM)


@pytest.mark.parametrize("name", list(_RANDOM))
def test_random_case(name: str) -> None:
    # A random case gives only bytes that must decode, and so must encode back to themselves.
    case = as_object(_RANDOM, name)
    assert case["in"] == "VALID"
    out = _bytes(as_str(case, "out"))
    assert rlp.decode(out) == _RANDOM_ITEMS[name]
    assert rlp.encode(_RANDOM_ITEMS[name]) == out


# The fault of each invalid case, as the error names it.
# The name of each case describes its fault:
# - bytesShouldBeSingleByte: a byte below 0x80 written with a prefix;
# - nonOptimalLongLength and wrongSizeList: a length below 56 written in the long form;
# - leadingZerosInLongLength and incorrectLengthInArray: a length with a leading zero byte;
# - lessThan, int32Overflow and emptyEncoding: an input shorter than its prefix announces.
# A short input gives the bytes announced, then the bytes available.
# randomRLP is a list, inside which a byte string writes its length with a leading zero byte.
# The decoder prefixes each fault with the stage and the error type.
_REJECTED = "input rejected: EthLib.Serialization.Rlp.RlpError."

_FAULTS = {
    "int32Overflow": "inputTooShort 1080863910568919042 2",
    "int32Overflow2": "inputTooShort 1080863910568919042 2",
    "wrongSizeList": "longFormForShortLength 1",
    "wrongSizeList2": "longFormForShortLength 1",
    "incorrectLengthInArray": "leadingZeroInLength",
    "randomRLP": "leadingZeroInLength",
    "bytesShouldBeSingleByte00": "singleByteWithPrefix 0",
    "bytesShouldBeSingleByte01": "singleByteWithPrefix 1",
    "bytesShouldBeSingleByte7F": "singleByteWithPrefix 127",
    "leadingZerosInLongLengthArray1": "leadingZeroInLength",
    "leadingZerosInLongLengthArray2": "leadingZeroInLength",
    "leadingZerosInLongLengthList1": "leadingZeroInLength",
    "leadingZerosInLongLengthList2": "leadingZeroInLength",
    "nonOptimalLongLengthArray1": "longFormForShortLength 16",
    "nonOptimalLongLengthArray2": "longFormForShortLength 1",
    "nonOptimalLongLengthList1": "longFormForShortLength 16",
    "nonOptimalLongLengthList2": "longFormForShortLength 3",
    "emptyEncoding": "inputTooShort 1 0",
    "lessThanShortLengthArray1": "inputTooShort 1 0",
    "lessThanShortLengthArray2": "inputTooShort 32 31",
    "lessThanShortLengthList1": "inputTooShort 5 3",
    "lessThanShortLengthList2": "inputTooShort 34 7",
    "lessThanLongLengthArray1": "inputTooShort 65536 6",
    "lessThanLongLengthArray2": "inputTooShort 64 16",
    "lessThanLongLengthList1": "inputTooShort 384 0",
    "lessThanLongLengthList2": "inputTooShort 18446744073709551615 8",
}


def test_every_invalid_case_has_a_fault() -> None:
    assert set(_FAULTS) == set(_INVALID)


@pytest.mark.parametrize("name", list(_INVALID))
def test_invalid_case(name: str) -> None:
    case = as_object(_INVALID, name)
    assert case["in"] == "INVALID"
    with raises(ValueError, _REJECTED + _FAULTS[name]):
        rlp.decode(_bytes(as_str(case, "out")))


# From here to the end mark below, cases of tests/test_rlp.py in ethereum/ethereum-rlp.
# Commit: a3cd3db0af816b26f63d216acf1de9d484e1d99b, by the Ethereum Foundation, under CC0 1.0.
# Each malformed case breaks one rule of Appendix B of the Yellow Paper, and its comment names it.
_MALFORMED = [
    # A long string announces 1 length byte, and none follows.
    pytest.param("b8", "inputTooShort 1 0", id="string-length-missing"),
    # A long list announces 1 length byte, and none follows.
    pytest.param("f8", "inputTooShort 1 0", id="list-length-missing"),
    # A long list announces 2 length bytes, and 1 follows.
    pytest.param("f901", "inputTooShort 2 1", id="list-length-cut"),
    # A long string announces 8 length bytes, and 7 follow.
    pytest.param("bf01" + "00" * 6, "inputTooShort 8 7", id="string-length-cut"),
    # The inner string needs 1 byte past the end of its list.
    pytest.param("c181", "inputTooShort 1 0", id="item-past-input"),
    # The inner string of c1 needs 2 bytes past the end of c1, though the input holds them.
    pytest.param("c4c1824142", "inputTooShort 2 0", id="string-past-parent"),
    # The length byte of the inner long string lies past the end of c1.
    pytest.param("c3c1b800", "inputTooShort 1 0", id="string-length-past-parent"),
    # The length byte of the inner long list lies past the end of c1.
    pytest.param("c3c1f800", "inputTooShort 1 0", id="list-length-past-parent"),
    # A string of 55 bytes in the long form: 55 is the largest length of the short form.
    # The first 57 bytes of the source case, which is b8 37 00 00 then 2^20 bytes 83.
    pytest.param("b8370000" + "83" * 53, "longFormForShortLength 55", id="string-55-long-form"),
    # A list of 55 bytes in the long form, here 55 items 00.
    pytest.param("f837" + "00" * 55, "longFormForShortLength 55", id="list-55-long-form"),
]


@pytest.mark.parametrize(("data", "fault"), _MALFORMED)
def test_malformed(data: str, fault: str) -> None:
    with raises(ValueError, _REJECTED + fault):
        rlp.decode(bytes.fromhex(data))


@pytest.mark.parametrize(
    ("size", "prefix"),
    [
        # The sizes of the source; each prefix is worked out from Appendix B.
        # The length takes 1 byte up to 255, 2 bytes up to 65535, 3 bytes up to 2^24 - 1.
        pytest.param(255, "b8ff", id="255"),
        pytest.param(256, "b90100", id="256"),
        pytest.param(65535, "b9ffff", id="65535"),
        pytest.param(65536, "ba010000", id="65536"),
        pytest.param(2**20, "ba100000", id="2^20"),
    ],
)
def test_long_string(size: int, prefix: str) -> None:
    # A string of 56 bytes or more is b7 plus the size of its length, then the length, then it.
    item = bytes([0x22]) * size
    out = bytes.fromhex(prefix) + item
    assert rlp.encode(item) == out
    assert rlp.decode(out) == item


# End of the cases of ethereum/ethereum-rlp, but for the two typed cases that name it below.


# Hand-built cases of the typed decoders, worked out from the rules of each type.


def test_scalar() -> None:
    # 82 04 00 holds 1024, and 80, the empty byte string, holds 0.
    assert rlp.decode_as("nat", bytes.fromhex("820400")) == 1024
    assert rlp.decode_as("nat", bytes.fromhex("80")) == 0


@pytest.mark.parametrize(
    ("data", "fault"),
    [
        # The byte string 00 holds no scalar: 0 encodes as 80.
        ("00", "leadingZeroInScalar"),
        # 82 00 01 holds no scalar: 1 encodes as 01.
        ("820001", "leadingZeroInScalar"),
        # c0, the empty list, holds no scalar.
        ("c0", "listAsScalar"),
    ],
)
def test_scalar_rejected(data: str, fault: str) -> None:
    with raises(ValueError, _REJECTED + fault):
        rlp.decode_as("nat", bytes.fromhex(data))


def test_word() -> None:
    assert rlp.decode_as("u256", bytes.fromhex("820400")) == 1024


def test_word_list_rejected() -> None:
    # c2 01 02 is a list, so it holds no word.
    with raises(ValueError, "input rejected: EthLib.Serialization.Rlp.RlpError.listAsScalar"):
        rlp.decode_as("u256", bytes.fromhex("c20102"))


def test_uint64() -> None:
    # 82 04 00 holds 1024, which fits in 64 bits.
    assert rlp.decode_as("uint64", bytes.fromhex("820400")) == 1024
    # 88 then 8 bytes ff holds 2^64 - 1, the largest 64-bit integer.
    assert rlp.decode_as("uint64", bytes.fromhex("88" + "ff" * 8)) == 2**64 - 1


def test_address() -> None:
    # 94 is the prefix of a 20-byte string, here the bytes 1 to 20.
    address = bytes(range(1, 21))
    decoded = rlp.decode_as("address", bytes([0x94]) + address)
    assert type(decoded) is bytes
    assert decoded == address


@pytest.mark.parametrize(
    ("data", "fault"),
    [
        # 80, the empty byte string, is a recipient but no address.
        pytest.param("80", "wrongLength 20 0", id="empty"),
        # 95 then 21 bytes is one byte too long for an address.
        pytest.param("95" + "01" * 21, "wrongLength 20 21", id="21-bytes"),
    ],
)
def test_address_rejected(data: str, fault: str) -> None:
    with raises(ValueError, _REJECTED + fault):
        rlp.decode_as("address", bytes.fromhex(data))


def test_bool() -> None:
    assert rlp.decode_as("bool", bytes.fromhex("80")) is False
    assert rlp.decode_as("bool", bytes.fromhex("01")) is True


def test_bool_two_rejected() -> None:
    # 02 holds no boolean: 2 is not below 2^1.
    with raises(ValueError, _REJECTED + "scalarTooLarge 2 1"):
        rlp.decode_as("bool", bytes.fromhex("02"))


def test_uint64_overflow_rejected() -> None:
    # 89 01 then 8 zero bytes holds 2^64: 9 bytes, longer than any 64-bit integer.
    with raises(ValueError, _REJECTED + "scalarTooLong 9 64"):
        rlp.decode_as("uint64", bytes.fromhex("89010000000000000000"))


def test_long_scalar_rejected() -> None:
    # ba 0f 42 40, then a million bytes 01: rejected on its length, before its value is read.
    with raises(ValueError, _REJECTED + "scalarTooLong 1000000 64"):
        rlp.decode_as("uint64", bytes.fromhex("ba0f4240") + bytes([1]) * 1_000_000)


def test_recipient_none() -> None:
    # 80, the empty byte string, is the recipient of a contract creation.
    assert rlp.decode_as("recipient", bytes.fromhex("80")) is None


def test_recipient_address() -> None:
    address = bytes(range(1, 21))
    assert rlp.decode_as("recipient", bytes([0x94]) + address) == address


def test_recipient_short_rejected() -> None:
    # 81 ff is one byte, which is no address.
    with raises(ValueError, _REJECTED + "wrongLength 20 1"):
        rlp.decode_as("recipient", bytes.fromhex("81ff"))


def test_list_as_address_rejected() -> None:
    # c0 is a list, so it holds no byte string.
    # Adapted to an address from decode_to(bytes, c0) at the same ethereum/ethereum-rlp pin.
    with raises(ValueError, _REJECTED + "listAsBytes"):
        rlp.decode_as("address", bytes.fromhex("c0"))


def test_string_as_list_rejected() -> None:
    # 80 is a byte string, so it holds no list.
    # Adapted from test_decode_to__dataclass_bytes_not_sequence at the same pin.
    with raises(ValueError, _REJECTED + "bytesAsList"):
        rlp.decode_as("list_nat", bytes.fromhex("80"))


def test_list_nat() -> None:
    # c2 01 02 holds the list of the integers 1 and 2.
    assert rlp.decode_as("list_nat", bytes.fromhex("c20102")) == [1, 2]


def test_unknown_kind_rejected() -> None:
    with raises(ValueError, "unknown RLP type"):
        # A wrong type on purpose: the test asserts the runtime rejection.
        rlp.decode_as("float", bytes.fromhex("80"))  # ty: ignore[no-matching-overload]


def test_kind_is_a_str() -> None:
    # The kind is read in Lean, so a kind given as bytes fails there with code 0.
    with raises(rlp.RlpError, "expected a str") as info:
        # A wrong type on purpose: the test asserts the runtime rejection.
        rlp.decode_as(b"nat", bytes.fromhex("80"))  # ty: ignore[no-matching-overload]
    assert info.value.code == 0


# The type checker checks what each overload returns.
# These lines never run, since the suites also run on Python 3.10, which lacks `assert_type`.
if TYPE_CHECKING:
    from typing import assert_type

    def check_overloads(kind: str) -> None:
        """Each kind reads as the Python type of its values, and a decoded value as an item."""
        # A kind typed only as str matches no overload, so it stays a type error.
        rlp.decode_as(kind, b"\x80")  # ty: ignore[no-matching-overload]
        assert_type(rlp.decode(b"\x80"), rlp.Item)
        assert_type(rlp.decode_as("nat", b"\x80"), int)
        assert_type(rlp.decode_as("u256", b"\x80"), int)
        assert_type(rlp.decode_as("uint64", b"\x80"), int)
        assert_type(rlp.decode_as("bool", b"\x80"), bool)
        assert_type(rlp.decode_as("address", b"\x80"), bytes)
        assert_type(rlp.decode_as("recipient", b"\x80"), bytes | None)
        assert_type(rlp.decode_as("list_nat", b"\x80"), list[int])
