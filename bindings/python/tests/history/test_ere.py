"""Ere files, built in the test, and built again from the pinned public pre-Merge history."""

# The layout follows formats/ere.md and types/0x6732.md of eth-clients/e2store-format-specs:
# https://github.com/eth-clients/e2store-format-specs/blob/09453d5c20b769042492a7a19bca9d73ada3d5ad/formats/ere.md
# Where that document leaves the layout open, the built files take EthLib's reading.
# The test writes the records, the index and the accumulator without EthLib.
# It takes only Keccak-256 and the Snappy framing from EthLib, which have suites of their own.

import dataclasses
from collections.abc import Sequence

import pytest

import archives
from e2store_files import accumulator_root, header_rlp, int64, record, rlp, scalar
from ethlib.cryptography import keccak
from ethlib.errors import EreError
from ethlib.execution.history import (
    EreBlock,
    EreFile,
    EreProof,
    decode_era1,
    decode_ere,
    encode_ere,
    ere_accumulator_root,
    ere_file_name,
)
from ethlib.networking import snappy
from raising import raises

VERSION = 0x6532
HEADER = 0x0300
BODY = 0x0400
TOTAL_DIFFICULTY = 0x0600
ACCUMULATOR = 0x0700
SLIM_RECEIPTS = 0x0A00
PROOF = 0x0B00
INDEX = 0x6732
UNKNOWN = 0x7777

# Era 0 of mainnet, the era1 file that the era1 suite pins.
ARCHIVE = "era1/mainnet-00000-5ec1ffb8"


def _chain(
    start: int,
    count: int,
    *,
    merge: int | None = None,
    receipts: bool = True,
    tds: bool = True,
    proofs: bool = True,
) -> list[EreBlock]:
    """Blocks from `start`; before `merge`, each has difficulty 1000 more than its number."""
    blocks: list[EreBlock] = []
    # After genesis, the first total difficulty is free, so a later era starts from any total.
    parent, td = bytes(32), 0 if start == 0 else 10**9
    for number in range(start, start + count):
        # A reader ignores the proof of block 0, so it reads back as the record, untyped.
        proof = EreProof(proof_type=number % 5, proof=bytes([number % 256]) * 3)
        if number == 0:
            proof = EreProof(proof_type=None, proof=b"no proof of the genesis block")
        difficulty = 1000 + number if merge is None or number < merge else 0
        header = header_rlp(parent, difficulty, number)
        td += difficulty
        blocks.append(
            EreBlock(
                header=header,
                body=rlp([[], []]),
                receipts=rlp([[b"", b"\x01", scalar(21000), []]]) if receipts else None,
                total_difficulty=td if tds else None,
                proof=proof if proofs else None,
                difficulty=difficulty,
            )
        )
        parent = keccak.keccak256(header)
    return blocks


def _pre_merge_root(blocks: Sequence[EreBlock]) -> bytes:
    """The accumulator of the blocks before the Merge, those of nonzero difficulty."""
    return accumulator_root(
        [(keccak.keccak256(b.header), b.total_difficulty or 0) for b in blocks if b.difficulty != 0]
    )


@dataclasses.dataclass(frozen=True, slots=True, kw_only=True)
class _Layout:
    """How the test writes a file, and the faults it puts in."""

    others: Sequence[tuple[int, bytes]] = ()
    # The accumulator to write: by default the root of the blocks before the Merge, if any.
    accumulator: bytes | None = None
    no_accumulator: bool = False
    # The parts of the index of each block, by type, in the order the index writes them.
    index_order: Sequence[int] | None = None
    component_count: int | None = None
    # A record written in place of the total difficulties and proofs, in that order.
    swap_tail: bool = False


def _proof_record(proof: EreProof) -> bytes:
    """The data of a Proof record; an untyped proof is the data itself."""
    if proof.proof_type is None:
        return proof.proof
    return snappy.encode_frames(rlp([scalar(proof.proof_type), proof.proof]))


def _file(start: int, blocks: Sequence[EreBlock], layout: _Layout | None = None) -> bytes:
    """The bytes of an ere file, with an index that points at each part of each block."""
    layout = layout or _Layout()
    out = record(VERSION, b"")
    where: dict[int, list[int]] = {}

    def run(type_: int, data: Sequence[bytes]) -> None:
        nonlocal out
        for item in data:
            where.setdefault(type_, []).append(len(out))
            out += record(type_, item)

    run(HEADER, [snappy.encode_frames(b.header) for b in blocks])
    run(BODY, [snappy.encode_frames(b.body) for b in blocks])
    run(SLIM_RECEIPTS, [snappy.encode_frames(b.receipts) for b in blocks if b.receipts is not None])
    proofs = [_proof_record(b.proof) for b in blocks if b.proof is not None]
    tds = [
        b.total_difficulty.to_bytes(32, "little") for b in blocks if b.total_difficulty is not None
    ]
    # `ere := ... | CompressedSlimReceipts* | Proofs* | TotalDifficulty* | ...`.
    if layout.swap_tail:
        run(TOTAL_DIFFICULTY, tds)
        run(PROOF, proofs)
    else:
        run(PROOF, proofs)
        run(TOTAL_DIFFICULTY, tds)
    for type_, data in layout.others:
        out += record(type_, data)
    has_tds = any(b.total_difficulty is not None for b in blocks)
    if not layout.no_accumulator and (layout.accumulator is not None or has_tds):
        out += record(ACCUMULATOR, layout.accumulator or _pre_merge_root(blocks))
    # `indexes := header-index | body-index | receipts-index? | difficulty-index? | proof-index?`.
    order = layout.index_order or [
        t for t in (HEADER, BODY, SLIM_RECEIPTS, TOTAL_DIFFICULTY, PROOF) if t in where
    ]
    index_start = len(out)
    index = int64(start)
    for i in range(len(blocks)):
        # A part missing for the block points at the start of the file.
        index += b"".join(
            int64((where[t][i] if i < len(where[t]) else 0) - index_start) for t in order
        )
    count = len(order) if layout.component_count is None else layout.component_count
    index += int64(count) + int64(len(blocks))
    return out + record(INDEX, index)


def _error(fault: str) -> str:
    return f"ere file rejected: EthLib.Execution.History.EreError.{fault}"


@pytest.mark.parametrize("receipts", [True, False])
@pytest.mark.parametrize("tds", [True, False])
@pytest.mark.parametrize("proofs", [True, False])
def test_every_profile_decodes_to_its_blocks(receipts: bool, tds: bool, proofs: bool) -> None:
    # A file holds total difficulties exactly when it holds a block before the Merge.
    start = 0 if tds else 8192
    merge = None if tds else 0
    blocks = _chain(start, 5, merge=merge, receipts=receipts, tds=tds, proofs=proofs)
    ere = decode_ere(_file(start, blocks))
    assert ere.starting_number == start
    assert ere.blocks == tuple(blocks)
    assert ere.others == ()
    # The index names each part by its type, so the count alone does not tell them apart.
    expected = [HEADER, BODY]
    expected += [SLIM_RECEIPTS] * receipts + [TOTAL_DIFFICULTY] * tds + [PROOF] * proofs
    assert ere.components == tuple(expected)
    assert ere.accumulator == (_pre_merge_root(blocks) if tds else None)


def test_four_parts_with_proofs_are_not_a_total_difficulty() -> None:
    # Header, body, receipts and proof: the fourth index points at the proofs.
    blocks = _chain(2 * 8192, 3, merge=0, tds=False)
    ere = decode_ere(_file(2 * 8192, blocks))
    assert ere.components == (HEADER, BODY, SLIM_RECEIPTS, PROOF)
    assert all(b.total_difficulty is None for b in ere.blocks)


def test_index_in_the_wrong_order_is_rejected() -> None:
    blocks = _chain(0, 2)
    order = [HEADER, BODY, SLIM_RECEIPTS, PROOF, TOTAL_DIFFICULTY]
    with raises(EreError, _error("componentOffset (i := 0) (k := 3)")):
        decode_ere(_file(0, blocks, _Layout(index_order=order)))


def test_index_without_a_part_is_rejected() -> None:
    blocks = _chain(0, 2)
    layout = _Layout(index_order=[HEADER, BODY, SLIM_RECEIPTS, PROOF], component_count=4)
    with raises(EreError, _error("componentCount (counted := 4) (held := 5)")):
        decode_ere(_file(0, blocks, layout))


@pytest.mark.parametrize("count", [0, 1, 6])
def test_component_count_out_of_range_is_rejected(count: int) -> None:
    blocks = _chain(0, 2)
    with raises(EreError, _error(f"componentRange (count := {count})")):
        decode_ere(_file(0, blocks, _Layout(component_count=count)))


def test_huge_count_without_components_is_rejected() -> None:
    data = _file(0, _chain(0, 1))
    # The index of one block of five parts is 64 bytes, after its 8-byte header.
    data = data[: len(data) - 8 - 64]
    # No part and 2^64 - 1 blocks: the 24 bytes match, and the count of parts is rejected.
    data += record(INDEX, int64(0) + int64(0) + int64(-1))
    with raises(EreError, _error("componentRange (count := 0)")):
        decode_ere(data)


def test_merge_file_fills_the_final_total_difficulty() -> None:
    # Blocks 0 to 2 are before the Merge, 3 to 5 after it.
    blocks = _chain(0, 6, merge=3)
    ere = decode_ere(_file(0, blocks))
    assert [b.total_difficulty for b in ere.blocks[3:]] == [blocks[2].total_difficulty] * 3
    # The accumulator covers only the blocks before the Merge.
    assert ere.accumulator == _pre_merge_root(blocks[:3])


def test_merge_file_with_a_root_over_every_block_is_rejected() -> None:
    blocks = _chain(0, 6, merge=3)
    every = accumulator_root(
        [(keccak.keccak256(b.header), b.total_difficulty or 0) for b in blocks]
    )
    fault = (
        f"accumulator (expected := 0x{_pre_merge_root(blocks).hex()}) (actual := 0x{every.hex()})"
    )
    with raises(EreError, _error(fault)):
        decode_ere(_file(0, blocks, _Layout(accumulator=every)))


def test_difficulty_after_the_merge_is_rejected() -> None:
    blocks = _chain(0, 4, merge=2, tds=False)
    # Block 3 keeps its parent link, but carries a difficulty again.
    header = header_rlp(keccak.keccak256(blocks[2].header), 7, 3)
    blocks[3] = dataclasses.replace(blocks[3], header=header, difficulty=7)
    with raises(EreError, _error("difficultyAfterMerge (i := 3)")):
        decode_ere(_file(0, blocks, _Layout(no_accumulator=True)))


def test_merge_file_whose_total_difficulty_grows_is_rejected() -> None:
    blocks = _chain(0, 4, merge=2)
    td = blocks[1].total_difficulty or 0
    blocks[3] = dataclasses.replace(blocks[3], total_difficulty=td + 1)
    with raises(
        EreError, _error(f"totalDifficulty (i := 3) (expected := {td}) (actual := {td + 1})")
    ):
        decode_ere(_file(0, blocks))


def test_post_merge_file_without_total_difficulty_decodes() -> None:
    blocks = _chain(8192, 3, merge=0, tds=False)
    ere = decode_ere(_file(8192, blocks))
    assert ere.blocks == tuple(blocks)
    assert ere.accumulator is None


def test_post_merge_file_with_total_difficulty_is_rejected() -> None:
    blocks = _chain(8192, 3, merge=0)
    with raises(EreError, _error("totalDifficultyAfterMerge")):
        decode_ere(_file(8192, blocks, _Layout(no_accumulator=True)))


def test_accumulator_without_total_difficulty_is_rejected() -> None:
    blocks = _chain(8192, 3, merge=0, tds=False)
    with raises(EreError, _error("accumulatorWithoutTotalDifficulty")):
        decode_ere(_file(8192, blocks, _Layout(accumulator=bytes(32))))


def test_pre_merge_file_without_total_difficulty_is_rejected() -> None:
    """The ere document: TotalDifficulty MUST be encoded for files that contain pre-merge blocks."""
    blocks = _chain(0, 3, tds=False)
    with raises(EreError, _error("totalDifficultyMissing")):
        decode_ere(_file(0, blocks))


def test_proof_of_stake_genesis_is_no_history_before_the_merge() -> None:
    """A genesis block of difficulty 1 and later blocks of none hold no history before the Merge."""
    blocks = _chain(0, 3, merge=1, tds=False)
    blocks[0] = dataclasses.replace(blocks[0], header=header_rlp(bytes(32), 1, 0), difficulty=1)
    parent = keccak.keccak256(blocks[0].header)
    blocks[1] = dataclasses.replace(blocks[1], header=header_rlp(parent, 0, 1))
    blocks[2] = dataclasses.replace(
        blocks[2], header=header_rlp(keccak.keccak256(blocks[1].header), 0, 2)
    )
    ere = decode_ere(_file(0, blocks))
    assert ere.blocks == tuple(blocks)
    with_tds = [dataclasses.replace(b, total_difficulty=1) for b in blocks]
    with raises(EreError, _error("totalDifficultyAfterMerge")):
        decode_ere(_file(0, with_tds, _Layout(no_accumulator=True)))


@pytest.mark.parametrize("tds", [True, False])
def test_genesis_alone_takes_either_form(tds: bool) -> None:
    """Block 0 of nonzero difficulty alone does not tell whether the network had proof of work."""
    blocks = _chain(0, 1, tds=tds)
    assert decode_ere(_file(0, blocks, _Layout(no_accumulator=True))).blocks == tuple(blocks)


def test_later_merge_file_without_total_difficulty_is_rejected() -> None:
    blocks = _chain(8192, 4, merge=8194, tds=False)
    with raises(EreError, _error("totalDifficultyMissing")):
        decode_ere(_file(8192, blocks))


def test_merge_file_without_total_difficulty_is_rejected() -> None:
    """A file across the Merge holds a block before it, so it needs the total difficulties."""
    blocks = _chain(0, 4, merge=2, tds=False)
    with raises(EreError, _error("totalDifficultyMissing")):
        decode_ere(_file(0, blocks))


def test_pre_merge_file_without_accumulator_decodes() -> None:
    blocks = _chain(0, 3)
    assert decode_ere(_file(0, blocks, _Layout(no_accumulator=True))).accumulator is None


def test_total_difficulty_before_proofs_is_rejected() -> None:
    blocks = _chain(0, 2)
    with raises(EreError, _error(f"misplacedRecord (type := {PROOF})")):
        decode_ere(_file(0, blocks, _Layout(swap_tail=True)))


def test_receipts_of_some_blocks_are_rejected() -> None:
    blocks = _chain(0, 3)
    blocks[1] = dataclasses.replace(blocks[1], receipts=None)
    with raises(
        EreError, _error(f"partCount (type := {SLIM_RECEIPTS}) (count := 2) (blocks := 3)")
    ):
        decode_ere(_file(0, blocks))


def test_other_records_are_kept() -> None:
    blocks = _chain(0, 2)
    ere = decode_ere(_file(0, blocks, _Layout(others=[(UNKNOWN, b"x"), (0x0000, b"")])))
    assert ere.others == ((UNKNOWN, b"x"), (0x0000, b""))


def test_start_off_a_batch_is_rejected() -> None:
    with raises(EreError, _error("startingNumber (number := 100)")):
        decode_ere(_file(100, _chain(100, 2)))


def test_wrong_number_is_rejected() -> None:
    with raises(EreError, _error("blockNumber (i := 0) (expected := 8192) (actual := 0)")):
        decode_ere(_file(8192, _chain(0, 2)))


def test_unknown_proof_type_is_rejected() -> None:
    blocks = _chain(0, 2)
    blocks[1] = dataclasses.replace(blocks[1], proof=EreProof(proof_type=5, proof=b""))
    with raises(EreError, _error("proofType (i := 1) (type := 5)")):
        decode_ere(_file(0, blocks))


def test_proof_of_block_0_is_not_read() -> None:
    blocks = _chain(0, 2, merge=0, tds=False)
    # Bytes that are no Snappy stream, kept as they are.
    blocks[0] = dataclasses.replace(blocks[0], proof=EreProof(proof_type=None, proof=b"x"))
    assert decode_ere(_file(0, blocks)).blocks == tuple(blocks)


def test_proof_after_block_0_is_read() -> None:
    blocks = _chain(8192, 2, merge=0, tds=False)
    # Bytes that are no Snappy stream are a bad proof after block 0.
    blocks[1] = dataclasses.replace(blocks[1], proof=EreProof(proof_type=None, proof=b"x"))
    fault = (
        "frame (i := 1) (EthLib.Networking.Snappy.FrameError.missingStreamIdentifier (some 120))"
    )
    with raises(EreError, _error(fault)):
        decode_ere(_file(8192, blocks))


def test_broken_parent_link_is_rejected() -> None:
    blocks = _chain(0, 3)
    blocks[2] = dataclasses.replace(blocks[2], header=header_rlp(bytes(32), 1002, 2))
    expected = keccak.keccak256(blocks[1].header).hex()
    fault = f"parentHash (i := 2) (expected := 0x{expected}) (actual := 0x{bytes(32).hex()})"
    with raises(EreError, _error(fault)):
        decode_ere(_file(0, blocks))


def test_wrong_genesis_total_difficulty_is_rejected() -> None:
    blocks = _chain(0, 2)
    blocks[0] = dataclasses.replace(blocks[0], total_difficulty=1001)
    with raises(EreError, _error("totalDifficulty (i := 0) (expected := 1000) (actual := 1001)")):
        decode_ere(_file(0, blocks, _Layout(no_accumulator=True)))


def test_wrong_size_accumulator_is_rejected() -> None:
    with raises(EreError, _error(f"wrongSize (type := {ACCUMULATOR}) (size := 31)")):
        decode_ere(_file(0, _chain(0, 2), _Layout(accumulator=bytes(31))))


def test_second_accumulator_is_rejected() -> None:
    blocks = _chain(0, 2)
    with raises(EreError, _error(f"misplacedRecord (type := {ACCUMULATOR})")):
        decode_ere(_file(0, blocks, _Layout(others=[(ACCUMULATOR, bytes(32))])))


def test_index_of_wrong_size_is_rejected() -> None:
    data = _file(0, _chain(0, 2))
    # The index of two blocks of five parts is 104 bytes; its last 8 bytes are the count.
    data = data[:-8] + int64(3)
    with raises(EreError, _error("indexSize (size := 104)")):
        decode_ere(data)


def test_wrong_block_count_is_rejected() -> None:
    data = _file(0, _chain(0, 2))
    # The index of two blocks of five parts is a record of 8 + 104 bytes.
    data = data[: len(data) - 112]
    data += record(INDEX, int64(0) + int64(0) * 5 + int64(5) + int64(1))
    with raises(EreError, _error("blockCount (counted := 1) (held := 2)")):
        decode_ere(data)


def test_file_without_index_is_rejected() -> None:
    data = _file(0, _chain(0, 1))
    with raises(EreError, _error("noIndex")):
        decode_ere(data + record(UNKNOWN, b""))


def test_file_without_blocks_is_rejected() -> None:
    data = record(VERSION, b"") + record(INDEX, int64(0) + int64(2) + int64(0))
    with raises(EreError, _error("noBlocks")):
        decode_ere(data)


@pytest.mark.parametrize(
    ("receipts", "proofs", "profile"),
    [
        (True, True, ""),
        (True, False, "-noproofs"),
        (False, True, "-noreceipts"),
        (False, False, "-noproofs-noreceipts"),
    ],
)
def test_file_name_carries_the_profile(receipts: bool, proofs: bool, profile: str) -> None:
    blocks = _chain(3 * 8192, 2, merge=0, receipts=receipts, tds=False, proofs=proofs)
    short = keccak.keccak256(blocks[-1].header)[:4].hex()
    name = ere_file_name("mainnet", _file(3 * 8192, blocks))
    assert name == f"mainnet-00003-{short}{profile}.ere"


def test_argument_of_wrong_type_is_rejected() -> None:
    with raises(EreError, "expected bytes"):
        # A wrong type on purpose: the test asserts the runtime rejection.
        decode_ere("ere")  # ty: ignore[invalid-argument-type]


@pytest.mark.parametrize("receipts", [True, False])
@pytest.mark.parametrize("tds", [True, False])
@pytest.mark.parametrize("proofs", [True, False])
def test_written_file_is_the_built_file(receipts: bool, tds: bool, proofs: bool) -> None:
    # The test builds each part with the framing that the writer uses, so the bytes agree.
    start = 0 if tds else 8192
    merge = None if tds else 0
    blocks = _chain(start, 5, merge=merge, receipts=receipts, tds=tds, proofs=proofs)
    data = _file(start, blocks, _Layout(others=[(UNKNOWN, b"x")]))
    assert encode_ere(decode_ere(data)) == data


def test_writer_finds_the_parts_from_the_blocks() -> None:
    blocks = _chain(0, 3, receipts=False)
    data = _file(0, blocks, _Layout())
    ere = decode_ere(data)
    # The list of the parts that the file holds is not read; the blocks tell them.
    assert encode_ere(dataclasses.replace(ere, components=())) == data


def test_starting_number_of_65_bits_is_not_written() -> None:
    ere = EreFile(
        starting_number=2**64,
        components=(HEADER, BODY),
        blocks=tuple(_chain(0, 1)),
        others=(),
        accumulator=None,
    )
    with raises(EreError, "a starting number of " + str(2**64) + ", not below 2^64"):
        encode_ere(ere)


def test_unknown_proof_type_is_not_written() -> None:
    blocks = _chain(0, 2)
    blocks[1] = dataclasses.replace(blocks[1], proof=EreProof(proof_type=5, proof=b""))
    ere = EreFile(
        starting_number=0,
        components=(HEADER, BODY, PROOF),
        blocks=tuple(blocks),
        others=(),
        accumulator=None,
    )
    with raises(EreError, "a proof type of 5, not 0 to 4"):
        encode_ere(ere)


def _ere(
    start: int,
    blocks: Sequence[EreBlock],
    *,
    others: Sequence[tuple[int, bytes]] = (),
    accumulator: bytes | None = None,
) -> EreFile:
    """The contents of an ere file for the writer, which reads no list of the parts."""
    return EreFile(
        starting_number=start,
        components=(),
        blocks=tuple(blocks),
        others=tuple(others),
        accumulator=accumulator,
    )


@pytest.mark.parametrize(("start", "block"), [(0, 1), (8192, 0), (8192, 2)])
def test_proof_without_a_type_away_from_genesis_is_not_written(start: int, block: int) -> None:
    blocks = _chain(start, 3)
    blocks[block] = dataclasses.replace(blocks[block], proof=EreProof(proof_type=None, proof=b"p"))
    message = f"a proof without a type at block {block}, not block 0 of a file that starts at 0"
    with raises(EreError, message) as info:
        encode_ere(_ere(start, blocks))
    assert info.value.code == 0


def test_proof_with_a_type_at_genesis_is_not_written() -> None:
    # The reader keeps the Proof record of block 0 unread, so a typed proof would not read back.
    blocks = _chain(0, 3)
    blocks[0] = dataclasses.replace(blocks[0], proof=EreProof(proof_type=0, proof=b"p"))
    message = "a proof with a type at block 0 of a file that starts at 0"
    with raises(EreError, message) as info:
        encode_ere(_ere(0, blocks))
    assert info.value.code == 0


@pytest.mark.parametrize("part", ["receipts", "total_difficulty", "proof"])
def test_blocks_with_different_parts_are_not_written(part: str) -> None:
    # The index has one column for each part, so block 2 cannot drop one that block 0 holds.
    blocks = _chain(8192, 3)
    blocks[2] = dataclasses.replace(blocks[2], **{part: None})
    with raises(EreError, "block 2 holds other parts than block 0") as info:
        encode_ere(_ere(8192, blocks))
    assert info.value.code == 0


@pytest.mark.parametrize("type_", [HEADER, PROOF, ACCUMULATOR, INDEX, VERSION])
def test_other_record_of_an_ere_type_is_not_written(type_: int) -> None:
    ere = _ere(0, _chain(0, 3), others=((type_, b"x"),))
    message = f"an other record of the type {type_}, a type of the ere document"
    with raises(EreError, message) as info:
        encode_ere(ere)
    assert info.value.code == 0


@pytest.mark.parametrize("merge", [None, 0, 3, 5])
def test_accumulator_root_covers_the_blocks_before_the_merge(merge: int | None) -> None:
    # In the epoch of the Merge, the blocks after it carry the final total difficulty.
    blocks = _chain(0, 5, merge=merge)
    root = ere_accumulator_root(blocks)
    assert root == _pre_merge_root(blocks)
    # The root comes from the headers, so it ignores the difficulty of the contents.
    assert ere_accumulator_root([dataclasses.replace(b, difficulty=0) for b in blocks]) == root
    # A file written with that root reads back with it.
    if merge != 0:
        assert decode_ere(encode_ere(_ere(0, blocks, accumulator=root))).accumulator == root


def test_accumulator_root_needs_each_total_difficulty() -> None:
    with raises(EreError, "no total difficulty at block 0") as info:
        ere_accumulator_root(_chain(8192, 2, merge=0, tds=False))
    assert info.value.code == 0


@pytest.mark.archive(ARCHIVE)
def test_mainnet_era_0_as_an_ere_file() -> None:
    # Before the Merge, an ere file without receipts and proofs holds the accumulator of era1.
    era1 = decode_era1(archives.download(ARCHIVE).read_bytes())
    blocks = [
        EreBlock(
            header=b.header,
            body=b.body,
            receipts=None,
            total_difficulty=b.total_difficulty,
            proof=None,
            # The test's builder reads no difficulty when it is given the accumulator.
            difficulty=0,
        )
        for b in era1.blocks
    ]
    data = _file(0, blocks, _Layout(accumulator=era1.accumulator))
    ere = decode_ere(data)
    assert len(ere.blocks) == 8192
    assert all(b.difficulty != 0 for b in ere.blocks)
    assert ere.accumulator == era1.accumulator
    short = keccak.keccak256(era1.blocks[-1].header)[:4].hex()
    assert ere_file_name("mainnet", data) == f"mainnet-00000-{short}-noproofs-noreceipts.ere"
    # The writer gives back the bytes that the test built.
    assert encode_ere(ere) == data
