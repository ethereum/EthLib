"""E2HS files, built in the test and pinned from the public history of the Portal network."""

# The layout follows formats/e2hs.md of eth-clients/e2store-format-specs:
# https://github.com/eth-clients/e2store-format-specs/blob/09453d5c20b769042492a7a19bca9d73ada3d5ad/formats/e2hs.md
# The pinned public file fixes what the document leaves open: each index counts from the file start.
# The test writes the records, the headers with proofs and the block index without EthLib.
# It takes only Keccak-256 and the Snappy framing from EthLib, which have suites of their own.

import dataclasses
from collections.abc import Sequence

import pytest

import archives
from e2store_files import header_rlp, int64, record, rlp
from ethlib.cryptography import keccak
from ethlib.errors import E2hsError
from ethlib.execution.history import (
    E2hsBlock,
    E2hsFile,
    decode_e2hs,
    e2hs_file_name,
    encode_e2hs,
)
from ethlib.networking import snappy
from raising import raises

VERSION = 0x6532
HEADER_WITH_PROOF = 0x0301
BODY = 0x0400
RECEIPTS = 0x0500
BLOCK_INDEX = 0x6632
UNKNOWN = 0x7777
BLOCKS = 8192

# Era 0 of mainnet: blocks 0 to 8191.
ARCHIVE = "e2hs/mainnet-00000-a6860fef"
MAINNET_GENESIS_HASH = "d4e56740f876aef8c010b86a40d5f56745a118d0906a34e69aec8c0db1cb8fa3"


def _with_proof(header: bytes, proof: bytes) -> bytes:
    """The SSZ of a container of two byte lists: two 4-byte offsets, then the two lists."""
    return (8).to_bytes(4, "little") + (8 + len(header)).to_bytes(4, "little") + header + proof


def _chain(start: int, count: int = BLOCKS) -> list[E2hsBlock]:
    """Blocks from the number `start`, each with a proof of a few bytes."""
    blocks: list[E2hsBlock] = []
    parent = bytes(32)
    for number in range(start, start + count):
        header = header_rlp(parent, 1000, number)
        blocks.append(
            E2hsBlock(
                header=header,
                proof=number.to_bytes(4, "little"),
                body=rlp([[], []]),
                receipts=rlp([]),
            )
        )
        parent = keccak.keccak256(header)
    return blocks


def _file(
    start: int,
    blocks: Sequence[E2hsBlock],
    *,
    others: Sequence[tuple[int, bytes]] = (),
    relative: bool = False,
) -> bytes:
    """The bytes of an e2hs file, with a block index that points at each header record."""
    out = record(VERSION, b"")
    headers = []
    for block in blocks:
        headers.append(len(out))
        out += record(
            HEADER_WITH_PROOF, snappy.encode_frames(_with_proof(block.header, block.proof))
        )
        out += record(BODY, snappy.encode_frames(block.body))
        out += record(RECEIPTS, snappy.encode_frames(block.receipts))
    for type_, data in others:
        out += record(type_, data)
    # The published files count each index from the start of the file.
    origin = len(out) if relative else 0
    index = int64(start) + b"".join(int64(h - origin) for h in headers) + int64(len(blocks))
    return out + record(BLOCK_INDEX, index)


def _error(fault: str) -> str:
    return f"e2hs file rejected: EthLib.Execution.History.E2hsError.{fault}"


@pytest.fixture(scope="module")
def chain() -> list[E2hsBlock]:
    return _chain(BLOCKS)


def test_valid_file_decodes_to_its_blocks(chain: list[E2hsBlock]) -> None:
    e2hs = decode_e2hs(_file(BLOCKS, chain))
    assert e2hs.starting_number == BLOCKS
    assert e2hs.blocks == tuple(chain)
    assert e2hs.others == ()


def test_other_records_are_kept(chain: list[E2hsBlock]) -> None:
    e2hs = decode_e2hs(_file(BLOCKS, chain, others=[(UNKNOWN, b"x")]))
    assert e2hs.others == ((UNKNOWN, b"x"),)


def test_file_name_carries_the_last_hash(chain: list[E2hsBlock]) -> None:
    short = keccak.keccak256(chain[-1].header)[:4].hex()
    assert e2hs_file_name("mainnet", _file(BLOCKS, chain)) == f"mainnet-00001-{short}.e2hs"


def test_file_of_fewer_blocks_is_rejected(chain: list[E2hsBlock]) -> None:
    with raises(E2hsError, _error("blockTotal (count := 8191)")):
        decode_e2hs(_file(BLOCKS, chain[:-1]))


def test_index_from_the_index_record_is_rejected(chain: list[E2hsBlock]) -> None:
    with raises(E2hsError, _error("blockOffset (i := 0)")):
        decode_e2hs(_file(BLOCKS, chain, relative=True))


def test_start_off_a_batch_is_rejected() -> None:
    with raises(E2hsError, _error("startingNumber (number := 100)")):
        decode_e2hs(_file(100, _chain(100)))


def test_wrong_number_is_rejected(chain: list[E2hsBlock]) -> None:
    with raises(E2hsError, _error("blockNumber (i := 0) (expected := 0) (actual := 8192)")):
        decode_e2hs(_file(0, chain))


def test_broken_parent_link_is_rejected(chain: list[E2hsBlock]) -> None:
    blocks = list(chain)
    blocks[5] = dataclasses.replace(blocks[5], header=header_rlp(bytes(32), 1000, BLOCKS + 5))
    expected = keccak.keccak256(blocks[4].header).hex()
    fault = f"parentHash (i := 5) (expected := 0x{expected}) (actual := 0x{bytes(32).hex()})"
    with raises(E2hsError, _error(fault)):
        decode_e2hs(_file(BLOCKS, blocks))


def test_header_longer_than_its_limit_is_rejected(chain: list[E2hsBlock]) -> None:
    blocks = list(chain)
    # A header list holds at most 2048 bytes.
    blocks[2] = dataclasses.replace(blocks[2], header=bytes(2049))
    with raises(
        E2hsError, _error("ssz (i := 2) (EthLib.Serialization.Ssz.Err.overLimit 2048 2049)")
    ):
        decode_e2hs(_file(BLOCKS, blocks))


def test_proof_longer_than_its_limit_is_rejected(chain: list[E2hsBlock]) -> None:
    blocks = list(chain)
    # A proof list holds at most 1024 bytes.
    blocks[3] = dataclasses.replace(blocks[3], proof=bytes(1025))
    fault = "ssz (i := 3) (EthLib.Serialization.Ssz.Err.overLimit 1024 1025)"
    with raises(E2hsError, _error(fault)):
        decode_e2hs(_file(BLOCKS, blocks))


def test_header_with_a_wrong_number_is_rejected(chain: list[E2hsBlock]) -> None:
    blocks = list(chain)
    # The header keeps its parent link but carries the number of the block after it.
    header = header_rlp(keccak.keccak256(blocks[6].header), 1000, BLOCKS + 8)
    blocks[7] = dataclasses.replace(blocks[7], header=header)
    fault = f"blockNumber (i := 7) (expected := {BLOCKS + 7}) (actual := {BLOCKS + 8})"
    with raises(E2hsError, _error(fault)):
        decode_e2hs(_file(BLOCKS, blocks))


def test_wrong_block_count_is_rejected(chain: list[E2hsBlock]) -> None:
    data = _file(BLOCKS, chain)
    # The index of 8192 blocks is a record of 8 + 16 + 8 * 8192 bytes.
    data = data[: len(data) - (24 + 8 * BLOCKS)]
    data += record(BLOCK_INDEX, int64(BLOCKS) + int64(8) + int64(1))
    with raises(E2hsError, _error(f"blockCount (counted := 1) (held := {BLOCKS})")):
        decode_e2hs(data)


def test_file_without_index_is_rejected(chain: list[E2hsBlock]) -> None:
    with raises(E2hsError, _error("noIndex")):
        decode_e2hs(_file(BLOCKS, chain) + record(UNKNOWN, b""))


def test_block_out_of_order_is_rejected(chain: list[E2hsBlock]) -> None:
    body = snappy.encode_frames(chain[-1].body)
    # A body after the last block, with no header before it.
    with raises(E2hsError, _error(f"misplacedRecord (type := {BODY})")):
        decode_e2hs(_file(BLOCKS, chain, others=[(BODY, body)]))


def test_cut_block_is_rejected(chain: list[E2hsBlock]) -> None:
    lone = snappy.encode_frames(_with_proof(chain[-1].header, b""))
    with raises(E2hsError, _error(f"misplacedRecord (type := {HEADER_WITH_PROOF})")):
        decode_e2hs(_file(BLOCKS, chain, others=[(HEADER_WITH_PROOF, lone)]))


def test_argument_of_wrong_type_is_rejected() -> None:
    with raises(E2hsError, "expected bytes"):
        # A wrong type on purpose: the test asserts the runtime rejection.
        decode_e2hs("e2hs")  # ty: ignore[invalid-argument-type]


def test_written_file_is_the_built_file(chain: list[E2hsBlock]) -> None:
    # The test builds each part with the framing that the writer uses, so the bytes agree.
    data = _file(BLOCKS, chain, others=[(UNKNOWN, b"x")])
    assert encode_e2hs(decode_e2hs(data)) == data


def test_proof_longer_than_its_limit_is_not_written(chain: list[E2hsBlock]) -> None:
    blocks = list(chain)
    blocks[3] = dataclasses.replace(blocks[3], proof=bytes(1025))
    e2hs = E2hsFile(starting_number=BLOCKS, blocks=tuple(blocks), others=())
    fault = "ssz (i := 3) (EthLib.Serialization.Ssz.Err.overLimit 1024 1025)"
    with raises(E2hsError, f"e2hs file not written: EthLib.Execution.History.E2hsError.{fault}"):
        encode_e2hs(e2hs)


def test_starting_number_of_65_bits_is_not_written(chain: list[E2hsBlock]) -> None:
    e2hs = E2hsFile(starting_number=2**64, blocks=tuple(chain), others=())
    with raises(E2hsError, "a starting number of " + str(2**64) + ", not below 2^64"):
        encode_e2hs(e2hs)


@pytest.mark.parametrize("type_", [HEADER_WITH_PROOF, RECEIPTS, BLOCK_INDEX])
def test_other_record_of_an_e2hs_type_is_not_written(chain: list[E2hsBlock], type_: int) -> None:
    e2hs = E2hsFile(starting_number=BLOCKS, blocks=tuple(chain), others=((type_, b"x"),))
    message = f"an other record of the type {type_}, a type of the e2hs document"
    with raises(E2hsError, message) as info:
        encode_e2hs(e2hs)
    assert info.value.code == 0


@pytest.mark.archive(ARCHIVE)
def test_mainnet_era_0() -> None:
    data = archives.download(ARCHIVE).read_bytes()
    e2hs = decode_e2hs(data)
    assert e2hs.starting_number == 0
    assert len(e2hs.blocks) == BLOCKS
    assert keccak.keccak256(e2hs.blocks[0].header).hex() == MAINNET_GENESIS_HASH
    assert e2hs_file_name("mainnet", data) == "mainnet-00000-a6860fef.e2hs"
    # Written again, the file reads back with the same contents.
    assert decode_e2hs(encode_e2hs(e2hs)) == e2hs
