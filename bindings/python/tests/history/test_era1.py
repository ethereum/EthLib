"""Era1 files, built in the test and pinned from the public pre-Merge history."""

# The layout follows formats/era1.md of eth-clients/e2store-format-specs at commit 09453d5c:
# https://github.com/eth-clients/e2store-format-specs/blob/09453d5c20b769042492a7a19bca9d73ada3d5ad/formats/era1.md
# Where that document leaves the layout open, the built files take EthLib's reading.
# The pinned public file checks that reading.
# The test writes the records, the block index and the accumulator without EthLib.
# It takes only Keccak-256 and the Snappy framing from EthLib, which have suites of their own.

import dataclasses
from collections.abc import Sequence

import pytest

import archives
from e2store_files import accumulator_root, header_rlp, int64, record, rlp
from ethlib.cryptography import keccak
from ethlib.errors import Era1Error
from ethlib.execution.history import (
    Era1Block,
    Era1File,
    decode_era1,
    encode_era1,
    era1_accumulator_root,
)
from ethlib.networking import snappy
from raising import raises, raises_shape

VERSION = 0x6532
HEADER = 0x0300
BODY = 0x0400
RECEIPTS = 0x0500
TOTAL_DIFFICULTY = 0x0600
ACCUMULATOR = 0x0700
BLOCK_INDEX = 0x6632
UNKNOWN = 0x7777

# Era 0 of mainnet: blocks 0 to 8191.
# Its name carries the first 4 bytes of its accumulator.
ARCHIVE = "era1/mainnet-00000-5ec1ffb8"
MAINNET_GENESIS_HASH = "d4e56740f876aef8c010b86a40d5f56745a118d0906a34e69aec8c0db1cb8fa3"


def _chain(start: int, count: int) -> list[Era1Block]:
    """Blocks from the number `start`, each with difficulty 1000 more than its number."""
    blocks: list[Era1Block] = []
    # After genesis, the first total difficulty is free, so a later era starts from any total.
    parent, td = bytes(32), 0 if start == 0 else 10**9
    for number in range(start, start + count):
        header = header_rlp(parent, 1000 + number, number)
        td += 1000 + number
        blocks.append(
            Era1Block(header=header, body=rlp([[], []]), receipts=rlp([]), total_difficulty=td)
        )
        parent = keccak.keccak256(header)
    return blocks


def _file(
    start: int,
    blocks: list[Era1Block],
    *,
    others: Sequence[tuple[int, bytes]] = (),
    accumulator: bytes | None = None,
    last_offset_shift: int = 0,
    count: int | None = None,
) -> bytes:
    """The bytes of an era1 file, with a block index that points at each header record."""
    out = record(VERSION, b"")
    headers = []
    for block in blocks:
        headers.append(len(out))
        out += record(HEADER, snappy.encode_frames(block.header))
        out += record(BODY, snappy.encode_frames(block.body))
        out += record(RECEIPTS, snappy.encode_frames(block.receipts))
        out += record(TOTAL_DIFFICULTY, block.total_difficulty.to_bytes(32, "little"))
    for type_, data in others:
        out += record(type_, data)
    if accumulator is None:
        accumulator = accumulator_root(
            [(keccak.keccak256(b.header), b.total_difficulty) for b in blocks]
        )
    out += record(ACCUMULATOR, accumulator)
    index_start = len(out)
    offsets = [h - index_start for h in headers]
    if offsets:
        offsets[-1] += last_offset_shift
    index = int64(start) + b"".join(int64(offset) for offset in offsets)
    index += int64(len(blocks) if count is None else count)
    return out + record(BLOCK_INDEX, index)


def _without_index(data: bytes, count: int) -> bytes:
    """The file without its BlockIndex record, which holds `count` offsets."""
    return data[: len(data) - 8 - (16 + 8 * count)]


def _error(fault: str) -> str:
    return f"era1 file rejected: EthLib.Execution.History.Era1Error.{fault}"


@pytest.mark.parametrize(("start", "count"), [(0, 0), (0, 1), (0, 5), (8192, 3)])
def test_valid_file_decodes_to_its_blocks(start: int, count: int) -> None:
    blocks = _chain(start, count)
    era1 = decode_era1(_file(start, blocks))
    assert era1.starting_number == start
    assert era1.blocks == tuple(blocks)
    assert era1.others == ()
    assert era1.accumulator == accumulator_root(
        [(keccak.keccak256(b.header), b.total_difficulty) for b in blocks]
    )


def test_other_records_are_kept() -> None:
    blocks = _chain(0, 2)
    era1 = decode_era1(_file(0, blocks, others=[(UNKNOWN, b"x"), (0x0000, b"")]))
    assert era1.others == ((UNKNOWN, b"x"), (0x0000, b""))


def test_full_era_of_8192_blocks_decodes() -> None:
    blocks = _chain(0, 8192)
    assert decode_era1(_file(0, blocks)).blocks == tuple(blocks)


def test_one_block_too_many_is_rejected() -> None:
    blocks = _chain(0, 8193)
    with raises(Era1Error, _error("tooManyBlocks (count := 8193)")):
        decode_era1(_file(0, blocks, accumulator=bytes(32)))


def test_file_without_version_is_rejected() -> None:
    data = _file(0, _chain(0, 1))
    # Without its Version record, the file starts with the header of its first block.
    fault = f"e2store (EthLib.Serialization.E2store.E2storeError.noVersion (some {HEADER}))"
    with raises(Era1Error, _error(fault)):
        decode_era1(data[8:])


def test_file_without_index_is_rejected() -> None:
    data = _file(0, _chain(0, 1))
    with raises(Era1Error, _error("noTrailer")):
        decode_era1(_without_index(data, 1))


def test_million_other_records_are_read() -> None:
    # The decoder reads every record and the last two without running out of stack.
    data = record(VERSION, b"") + record(UNKNOWN, b"") * 1_000_000
    with raises(Era1Error, _error("noTrailer")):
        decode_era1(data)


def test_quarter_million_empty_blocks_are_read() -> None:
    # A million records in block order, then no trailer.
    block = b"".join(record(t, b"") for t in (HEADER, BODY, RECEIPTS, TOTAL_DIFFICULTY))
    with raises(Era1Error, _error("noTrailer")):
        decode_era1(record(VERSION, b"") + block * 250_000)


def test_cut_block_is_rejected() -> None:
    blocks = _chain(0, 2)
    # A lone header among the other records is a block cut short.
    lone = snappy.encode_frames(blocks[1].header)
    with raises(Era1Error, _error("misplacedRecord (type := 768)")):
        decode_era1(_file(0, blocks[:1], others=[(HEADER, lone)]))


def test_wrong_size_total_difficulty_is_rejected() -> None:
    block = _chain(0, 1)[0]
    out = record(VERSION, b"") + record(HEADER, snappy.encode_frames(block.header))
    out += record(BODY, snappy.encode_frames(block.body))
    out += record(RECEIPTS, snappy.encode_frames(block.receipts))
    out += record(TOTAL_DIFFICULTY, bytes(31))
    out += record(ACCUMULATOR, bytes(32))
    # The header record follows the Version record, which is 8 bytes.
    header_start = len(record(VERSION, b""))
    index_start = len(out)
    out += record(BLOCK_INDEX, int64(0) + int64(header_start - index_start) + int64(1))
    with raises(Era1Error, _error("wrongSize (type := 1536) (size := 31)")):
        decode_era1(out)


def test_wrong_size_accumulator_is_rejected() -> None:
    with raises(Era1Error, _error("wrongSize (type := 1792) (size := 31)")):
        decode_era1(_file(0, _chain(0, 2), accumulator=bytes(31)))


@pytest.mark.parametrize("count", [1, 3])
def test_wrong_block_count_is_rejected(count: int) -> None:
    data = _without_index(_file(0, _chain(0, 2)), 2)
    index = int64(0) + int64(0) * count + int64(count)
    with raises(Era1Error, _error(f"blockCount (counted := {count}) (held := 2)")):
        decode_era1(data + record(BLOCK_INDEX, index))


def test_index_of_wrong_size_is_rejected() -> None:
    data = _file(0, _chain(0, 2))
    index = data[len(data) - (16 + 8 * 2) :] + bytes(1)
    # An index of two entries has 32 bytes, and this one has a byte more.
    fault = "e2store (EthLib.Serialization.E2store.E2storeError.indexSize 33)"
    with raises(Era1Error, _error(fault)):
        decode_era1(_without_index(data, 2) + record(BLOCK_INDEX, index))


@pytest.mark.parametrize("shift", [-1, 1, 8])
def test_offset_off_its_header_is_rejected(shift: int) -> None:
    with raises(Era1Error, _error("blockOffset (i := 2)")):
        decode_era1(_file(0, _chain(0, 3), last_offset_shift=shift))


def test_bad_frame_is_rejected() -> None:
    blocks = _chain(0, 2)
    data = bytearray(_file(0, blocks))
    # Flip a bit of the checksum of the first data chunk of the second body record.
    tag = record(BODY, snappy.encode_frames(blocks[1].body))[:8]
    body = data.index(tag, data.index(tag) + 1)
    data[body + 8 + 10 + 4] ^= 1
    with raises_shape(
        Era1Error,
        _error("frame (i := 1) (EthLib.Networking.Snappy.FrameError.checksumMismatch {n} {n})"),
    ):
        decode_era1(bytes(data))


def test_body_that_is_not_one_item_is_rejected() -> None:
    blocks = _chain(0, 2)
    blocks[1] = dataclasses.replace(blocks[1], body=rlp([]) + b"\x00")
    with raises(
        Era1Error, _error("rlp (i := 1) (EthLib.Serialization.Rlp.RlpError.trailingBytes 1)")
    ):
        decode_era1(_file(0, blocks))


def test_receipts_that_are_not_one_item_are_rejected() -> None:
    blocks = _chain(0, 2)
    blocks[0] = dataclasses.replace(blocks[0], receipts=b"")
    with raises(
        Era1Error, _error("rlp (i := 0) (EthLib.Serialization.Rlp.RlpError.inputTooShort 1 0)")
    ):
        decode_era1(_file(0, blocks))


def test_header_with_too_few_fields_is_rejected() -> None:
    blocks = _chain(0, 1)
    # A list of 7 fields has neither a difficulty nor a number, the ninth field.
    blocks[0] = dataclasses.replace(blocks[0], header=rlp([bytes(32)] * 7))
    with raises(
        Era1Error, _error("rlp (i := 0) (EthLib.Serialization.Rlp.RlpError.wrongFieldCount 9 7)")
    ):
        decode_era1(_file(0, blocks))


def test_wrong_start_is_rejected() -> None:
    with raises(Era1Error, _error("blockNumber (i := 0) (expected := 1) (actual := 0)")):
        decode_era1(_file(1, _chain(0, 3)))


def test_wrong_number_is_rejected() -> None:
    blocks = _chain(0, 3)
    # The last header keeps its parent link but carries the number 3.
    header = header_rlp(keccak.keccak256(blocks[1].header), 1002, 3)
    blocks[2] = dataclasses.replace(blocks[2], header=header)
    with raises(Era1Error, _error("blockNumber (i := 2) (expected := 2) (actual := 3)")):
        decode_era1(_file(0, blocks))


def test_broken_parent_link_is_rejected() -> None:
    blocks = _chain(0, 3)
    header = header_rlp(bytes(32), 1002, 2)
    blocks[2] = dataclasses.replace(blocks[2], header=header)
    expected = keccak.keccak256(blocks[1].header).hex()
    fault = f"parentHash (i := 2) (expected := 0x{expected}) (actual := 0x{bytes(32).hex()})"
    with raises(Era1Error, _error(fault)):
        decode_era1(_file(0, blocks))


@pytest.mark.parametrize(("index", "start"), [(0, 0), (2, 0), (1, 100)])
def test_wrong_total_difficulty_is_rejected(index: int, start: int) -> None:
    blocks = _chain(start, 3)
    block = blocks[index]
    blocks[index] = dataclasses.replace(block, total_difficulty=block.total_difficulty + 1)
    # The chain gives the block its old total difficulty, and the file holds one more.
    td = block.total_difficulty
    fault = f"totalDifficulty (i := {index}) (expected := {td}) (actual := {td + 1})"
    with raises(Era1Error, _error(fault)):
        decode_era1(_file(start, blocks))


def test_first_total_difficulty_after_genesis_is_free() -> None:
    blocks = _chain(100, 1)
    blocks[0] = dataclasses.replace(blocks[0], total_difficulty=blocks[0].total_difficulty + 7)
    assert decode_era1(_file(100, blocks)).blocks == tuple(blocks)


def test_wrong_accumulator_is_rejected() -> None:
    blocks = _chain(0, 2)
    root = accumulator_root([(keccak.keccak256(b.header), b.total_difficulty) for b in blocks])
    fault = f"accumulator (expected := 0x{root.hex()}) (actual := 0x{bytes(32).hex()})"
    with raises(Era1Error, _error(fault)):
        decode_era1(_file(0, blocks, accumulator=bytes(32)))


def test_argument_of_wrong_type_is_rejected() -> None:
    with raises(Era1Error, "expected bytes"):
        # A wrong type on purpose: the test asserts the runtime rejection.
        decode_era1("era1")  # ty: ignore[invalid-argument-type]


@pytest.mark.parametrize(("start", "count"), [(0, 0), (0, 5), (8192, 3)])
def test_written_file_is_the_built_file(start: int, count: int) -> None:
    # The test builds each part with the framing that the writer uses, so the bytes agree.
    data = _file(start, _chain(start, count), others=[(UNKNOWN, b"x")])
    assert encode_era1(decode_era1(data)) == data


def test_total_difficulty_of_257_bits_is_not_written() -> None:
    blocks = [dataclasses.replace(_chain(0, 1)[0], total_difficulty=2**256)]
    era1 = Era1File(starting_number=0, blocks=tuple(blocks), others=(), accumulator=bytes(32))
    with raises(Era1Error, "a total difficulty of " + str(2**256) + ", not below 2^256"):
        encode_era1(era1)


def test_starting_number_of_65_bits_is_not_written() -> None:
    era1 = Era1File(starting_number=2**64, blocks=(), others=(), accumulator=bytes(32))
    with raises(Era1Error, "a starting number of " + str(2**64) + ", not below 2^64"):
        encode_era1(era1)


@pytest.mark.parametrize("type_", [HEADER, TOTAL_DIFFICULTY, ACCUMULATOR, VERSION, BLOCK_INDEX])
def test_other_record_of_an_era1_type_is_not_written(type_: int) -> None:
    blocks = _chain(0, 2)
    era1 = Era1File(
        starting_number=0,
        blocks=tuple(blocks),
        others=((type_, b"x"),),
        accumulator=era1_accumulator_root(blocks),
    )
    message = f"an other record of the type {type_}, a type of the era1 document"
    with raises(Era1Error, message) as info:
        encode_era1(era1)
    assert info.value.code == 0


@pytest.mark.parametrize(("start", "count"), [(0, 0), (0, 5), (8192, 3)])
def test_accumulator_root_is_the_root_of_the_header_records(start: int, count: int) -> None:
    blocks = _chain(start, count)
    root = era1_accumulator_root(blocks)
    assert root == accumulator_root(
        [(keccak.keccak256(b.header), b.total_difficulty) for b in blocks]
    )
    # A file written with that root reads back with the same contents.
    era1 = Era1File(starting_number=start, blocks=tuple(blocks), others=(), accumulator=root)
    assert decode_era1(encode_era1(era1)) == era1


@pytest.mark.archive(ARCHIVE)
def test_mainnet_era_0() -> None:
    data = archives.download(ARCHIVE).read_bytes()
    era1 = decode_era1(data)
    assert era1.starting_number == 0
    assert len(era1.blocks) == 8192
    assert era1.accumulator.hex().startswith("5ec1ffb8")
    assert keccak.keccak256(era1.blocks[0].header).hex() == MAINNET_GENESIS_HASH
    # The genesis difficulty is 2^34.
    assert era1.blocks[0].total_difficulty == 2**34
    assert era1.accumulator == accumulator_root(
        [(keccak.keccak256(b.header), b.total_difficulty) for b in era1.blocks]
    )
    assert era1_accumulator_root(era1.blocks) == era1.accumulator
    # Written again, the file reads back with the same contents.
    assert decode_era1(encode_era1(era1)) == era1
