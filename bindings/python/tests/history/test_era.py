"""Era files, built in the test from the blocks and states of the ssz_static vectors."""

# The layout follows formats/era.md of eth-clients/e2store-format-specs at commit 09453d5c:
# https://github.com/eth-clients/e2store-format-specs/blob/09453d5c20b769042492a7a19bca9d73ada3d5ad/formats/era.md
# No public era file is pinned: none is served from a host that names no implementation.
# The test writes the records, the indices and the block roots without EthLib.
# It takes the block bodies and the states from the vendored ssz_static vectors of consensus-specs.
# Each state gets the slot, the fork version and the block roots of its era, at fixed offsets.
# It takes only Snappy from EthLib: the framing, and the blocks that hold the vectors.
# Each has a suite of its own.

import dataclasses
import hashlib
from pathlib import Path

import pytest

import yaml_values
from ethlib.consensus.history import EraError, EraFile, check_era_boundary, decode_era
from ethlib.networking import snappy
from json_values import as_str
from raising import raises

VECTORS = Path(__file__).resolve().parents[4] / "tests" / "consensus" / "ssz_static" / "minimal"

VERSION = 0x6532
BLOCK = 0x0100
STATE = 0x0200
SLOT_INDEX = 0x6932
UNKNOWN = 0x7777

# The mainnet preset: 8192 slots per era, and 8192 epochs of slashings.
MAINNET_SLOTS_PER_ERA = 8192
MAINNET_EPOCHS_PER_SLASHINGS_VECTOR = 8192

# The slots without a block of era 15 of mainnet, by their index in the era.
# The published file mainnet-00015-d60a0e74.era has these 98 empty slots.
# Its sha256 is 14cea4e033055438aaed8037dec36ff953ff1e5eaf26aa23f995fbc515f52ccc.
# It stores each one as minus the position of its index of blocks, and none as 0.
MAINNET_ERA_15_EMPTY = tuple(
    int(index)
    for index in """
    0 9 110 125 231 399 421 445 797 818 864 943 1209 1227 1248 1315 1337 1383 1408 1421 1584
    1623 1672 1755 1922 1938 2051 2100 2126 2208 2301 2317 2560 2624 2823 2852 2884 2996 3072
    3073 3136 3176 3184 3197 3296 3333 3341 3458 3465 3475 3680 3712 3717 3820 4053 4178 4222
    4224 4243 4262 4326 4609 4702 4775 4896 4988 5068 5162 5167 5190 5469 5696 5713 5760 5978
    5984 5992 6008 6198 6217 6269 6304 6531 6559 6590 6908 7241 7427 7448 7456 7458 7523 7680
    7721 7761 7855 7866 8002
""".split()
)

# The minimal preset: 8 slots per epoch, 64 slots per era.
SLOTS_PER_EPOCH = 8
SLOTS_PER_ERA = 64

# Phase 0 until epoch 8, then Altair, Bellatrix from epoch 12, and Capella from epoch 16.
# So era 1 holds Phase 0 blocks and an Altair state, and era 2 holds blocks of two forks.
CONFIG = {"ALTAIR_FORK_EPOCH": 8, "BELLATRIX_FORK_EPOCH": 12, "CAPELLA_FORK_EPOCH": 16}
FORKS = [(16, "capella", "shapella"), (12, "bellatrix", "bellatrix"), (8, "altair", "altair")]
VERSIONS = {"phase0": 0, "altair": 1, "bellatrix": 2, "capella": 3}

# Where a state of every fork holds its slot, the version of its fork, and its block roots.
SLOT_AT = 40
CURRENT_VERSION_AT = 52
BLOCK_ROOTS_AT = 176
# The offset of the historical roots, after the block roots and the state roots.
HISTORICAL_ROOTS_AT = BLOCK_ROOTS_AT + 2 * 32 * SLOTS_PER_ERA


def _fork(slot: int) -> tuple[str, str]:
    """The fork of a slot: its directory in the vectors and its name in EthLib."""
    for epoch, directory, name in FORKS:
        if slot // SLOTS_PER_EPOCH >= epoch:
            return directory, name
    return "phase0", "phase0"


def _vector(fork: str, container: str) -> tuple[bytes, bytes]:
    """The bytes and the root of the ssz_one case, in which each list holds one element."""
    case = VECTORS / fork / "ssz_static" / container / "ssz_one" / "case_0"
    data = snappy.decompress((case / "serialized.ssz_snappy").read_bytes())
    root = as_str(yaml_values.load(case / "roots.yaml"), "root")
    return data, bytes.fromhex(root.removeprefix("0x"))


def _sha256(data: bytes) -> bytes:
    return hashlib.sha256(data).digest()


def _block_root(slot: int, proposer: int, parent: bytes, state_root: bytes, body: bytes) -> bytes:
    """The root of a block of five fields, padded to eight leaves."""
    leaves = [
        slot.to_bytes(32, "little"),
        proposer.to_bytes(32, "little"),
        parent,
        state_root,
        body,
        *[bytes(32)] * 3,
    ]
    while len(leaves) > 1:
        leaves = [_sha256(a + b) for a, b in zip(leaves[::2], leaves[1::2], strict=True)]
    return leaves[0]


@dataclasses.dataclass(frozen=True, slots=True)
class Block:
    """A signed block built in the test, with its root."""

    slot: int
    fork: str
    data: bytes
    root: bytes


def _block(slot: int, *, slot_field: int | None = None) -> Block:
    """A signed block at the slot, with the body of the vector of its fork and a zero signature."""
    directory, name = _fork(slot)
    body, body_root = _vector(directory, "BeaconBlockBody")
    return _signed_block(slot, name, body, body_root, slot_field)


def _signed_block(
    slot: int, name: str, body: bytes, body_root: bytes, slot_field: int | None = None
) -> Block:
    """A signed block at the slot of the fork `name`, with the body and a zero signature."""
    written = slot if slot_field is None else slot_field
    parent, state_root = bytes([1]) * 32, bytes([2]) * 32
    # The block: slot, proposer, parent root, state root, then the offset of the body, 84.
    message = written.to_bytes(8, "little") + (7).to_bytes(8, "little") + parent + state_root
    message += (84).to_bytes(4, "little") + body
    # The signed block: the offset of the message, 100, then the signature.
    data = (100).to_bytes(4, "little") + bytes(96) + message
    return Block(slot, name, data, _block_root(written, 7, parent, state_root, body_root))


def _state(slot: int, block_roots: list[bytes]) -> tuple[str, bytes]:
    """A state of the fork of the slot, at the slot, with its version and the block roots."""
    directory, name = _fork(slot)
    path = VECTORS / directory / "ssz_static" / "BeaconState" / "ssz_one" / "case_0"
    state = bytearray(snappy.decompress((path / "serialized.ssz_snappy").read_bytes()))
    state[SLOT_AT : SLOT_AT + 8] = slot.to_bytes(8, "little")
    state[CURRENT_VERSION_AT : CURRENT_VERSION_AT + 4] = bytes([VERSIONS[directory], 0, 0, 1])
    for i, root in enumerate(block_roots):
        state[BLOCK_ROOTS_AT + 32 * i : BLOCK_ROOTS_AT + 32 * (i + 1)] = root
    return name, bytes(state)


def _record(type_: int, data: bytes) -> bytes:
    """An e2store record: a 2-byte type, a 4-byte little-endian length, 2 zero bytes, the data."""
    return type_.to_bytes(2, "big") + len(data).to_bytes(4, "little") + bytes(2) + data


def _index(start: int, offsets: list[int]) -> bytes:
    """The data of a SlotIndex record: the first slot, each offset, then the count."""
    fields = [start, *offsets, len(offsets)]
    return b"".join(n.to_bytes(8, "little", signed=True) for n in fields)


def _roots(first: int, blocks: list[Block]) -> list[bytes]:
    """The block roots of the era from the slot `first`, by slot modulo the era length."""
    by_slot = {block.slot: block.root for block in blocks}
    # The root before the first block of the era is that of a block of the era before.
    root = bytes([0xAA]) * 32
    roots: list[bytes] = []
    for slot in range(first, first + SLOTS_PER_ERA):
        root = by_slot.get(slot, root)
        roots.append(root)
    return roots


@dataclasses.dataclass(frozen=True, slots=True)
class Group:
    """What a test asks of one group: its era, its blocks and the changes to make."""

    era: int
    blocks: list[Block] = dataclasses.field(default_factory=list)
    others: list[tuple[int, bytes]] = dataclasses.field(default_factory=list)
    roots: list[bytes] | None = None
    # The slot of the state, and of its index, after the end of the era.
    slot_shift: int = 0
    drop_block_index: bool = False
    block_start_shift: int = 0
    # Entries of 0 after the last slot of the era.
    extra_entries: int = 0
    shift: dict[int, int] = dataclasses.field(default_factory=dict)
    unindexed: set[int] = dataclasses.field(default_factory=set)
    # Slots without a block whose entry is 1, a position that holds no block record.
    phantom: set[int] = dataclasses.field(default_factory=set)
    # Where the entry of a slot without a block points, from the Version record of the group.
    # None writes 0.
    empty_at: int | None = None
    state_index_start: int | None = None
    state_offset_shift: int = 0
    version: bytes | None = None
    historical_root: bytes | None = None


def _group(group: Group, at: int) -> tuple[bytes, bytes]:
    """The bytes of a group whose Version record starts at `at`, and the bytes of its state."""
    slot = group.era * SLOTS_PER_ERA + group.slot_shift
    first = slot - SLOTS_PER_ERA
    roots = _roots(first, group.blocks) if group.roots is None else group.roots
    _, state = _state(slot, roots if group.era else [])
    if group.version is not None:
        state = state[:CURRENT_VERSION_AT] + group.version + state[CURRENT_VERSION_AT + 4 :]
    if group.historical_root is not None:
        at_root = int.from_bytes(state[HISTORICAL_ROOTS_AT : HISTORICAL_ROOTS_AT + 4], "little")
        state = state[:at_root] + group.historical_root + state[at_root + 32 :]
    out = _record(VERSION, b"")
    starts = {}
    for block in group.blocks:
        starts[block.slot] = at + len(out)
        out += _record(BLOCK, snappy.encode_frames(block.data))
    state_at = at + len(out)
    out += _record(STATE, snappy.encode_frames(state))
    for type_, data in group.others:
        out += _record(type_, data)
    if group.era > 0 and not group.drop_block_index:
        index_at = at + len(out)
        offsets = [
            starts[s] - index_at + group.shift.get(s, 0)
            if s in starts and s not in group.unindexed
            else 1
            if s in group.phantom
            else 0
            if group.empty_at is None
            else at + group.empty_at - index_at
            for s in range(first, first + SLOTS_PER_ERA)
        ]
        offsets += [0] * group.extra_entries
        out += _record(SLOT_INDEX, _index(first + group.block_start_shift, offsets))
    index_at = at + len(out)
    start = slot if group.state_index_start is None else group.state_index_start
    out += _record(SLOT_INDEX, _index(start, [state_at - index_at + group.state_offset_shift]))
    return out, state


def _file(*groups: Group) -> tuple[bytes, list[bytes]]:
    """The bytes of a file of the groups, and the bytes of the state of each."""
    out = b""
    states: list[bytes] = []
    for group in groups:
        data, state = _group(group, len(out))
        out += data
        states.append(state)
    return out, states


def _decode(data: bytes) -> EraFile:
    return decode_era("minimal", data, CONFIG)


def _error(fault: str) -> str:
    return f"era file rejected: EthLib.Consensus.History.EraError.{fault}"


def _historical_roots(state: bytes) -> bytes:
    """The bytes of the historical roots of a state of one root, from their offset."""
    start = int.from_bytes(state[HISTORICAL_ROOTS_AT : HISTORICAL_ROOTS_AT + 4], "little")
    return state[start : start + 32]


ERA_1_BLOCKS = [1, 2, 5, 63]
ERA_2_BLOCKS = [64, 100, 127]


def test_genesis_group_names_the_file_by_the_genesis_validators_root() -> None:
    data, (state,) = _file(Group(0))
    era = _decode(data)
    (group,) = era.groups
    assert (group.era, group.blocks, group.state_fork, group.state) == (0, (), "phase0", state)
    # The genesis validators root follows the 8 bytes of the genesis time.
    assert era.name == f"minimal-00000-{state[8:12].hex()}.era"


def test_era_1_has_its_blocks_and_its_state() -> None:
    blocks = [_block(slot) for slot in ERA_1_BLOCKS]
    data, (state,) = _file(Group(1, blocks))
    era = _decode(data)
    (group,) = era.groups
    assert group.era == 1
    assert group.state == state
    assert group.state_fork == "altair"
    assert [(b.slot, b.fork, b.block, b.root) for b in group.blocks] == [
        (b.slot, b.fork, b.data, b.root) for b in blocks
    ]
    # Before Capella, the root of era 1 is the first historical root.
    assert era.name == f"minimal-00001-{_historical_roots(state)[:4].hex()}.era"


def test_blocks_of_two_forks_in_one_era() -> None:
    blocks = [_block(slot) for slot in ERA_2_BLOCKS]
    era = _decode(_file(Group(2, blocks))[0])
    (group,) = era.groups
    assert [(b.slot, b.fork) for b in group.blocks] == [
        (64, "altair"),
        (100, "bellatrix"),
        (127, "bellatrix"),
    ]
    assert group.state_fork == "shapella"


def test_capella_state_after_its_one_historical_root_names_by_its_summary() -> None:
    data, (state,) = _file(Group(2, [_block(slot) for slot in ERA_2_BLOCKS]))
    # The summary of era 1 is the last field, 64 bytes; its root hashes its two roots.
    root = _sha256(state[-64:])
    assert _decode(data).name == f"minimal-00002-{root[:4].hex()}.era"


def test_groups_name_the_file_by_the_lowest_era_and_the_root_of_the_highest() -> None:
    data, states = _file(
        Group(2, [_block(slot) for slot in ERA_2_BLOCKS]),
        Group(0),
        Group(1, [_block(slot) for slot in ERA_1_BLOCKS]),
    )
    era = _decode(data)
    assert [group.era for group in era.groups] == [2, 0, 1]
    assert [group.state for group in era.groups] == states
    assert era.name == f"minimal-00000-{_sha256(states[0][-64:])[:4].hex()}.era"


def test_state_without_root_for_its_era_leaves_no_name() -> None:
    # The Capella state of era 3 has one historical root and one summary, so none for era 2.
    data, _ = _file(Group(3))
    assert _decode(data).name is None


def test_era_of_empty_slots_only() -> None:
    (group,) = _decode(_file(Group(1))[0]).groups
    assert group.blocks == ()


@pytest.mark.parametrize("empty_at", [None, 0])
def test_empty_first_slot_repeats_the_last_root_of_the_previous_era(empty_at: int | None) -> None:
    # In the minimal preset the first slot of era 2 is 64.
    # With no blocks, slots 63 and 64 both hold the repeated root of 32 bytes of 0xaa.
    previous, _ = _file(Group(1))
    current, _ = _file(Group(2, empty_at=empty_at))
    assert check_era_boundary("minimal", previous, current, CONFIG) is True
    # A different repeated root still passes the checks within the file.
    other, _ = _file(Group(2, empty_at=empty_at, roots=[bytes(32)] * SLOTS_PER_ERA))
    assert _decode(other).groups[0].era == 2
    assert check_era_boundary("minimal", previous, other, CONFIG) is False


def test_empty_first_slot_of_a_later_group_points_at_its_own_version_record() -> None:
    # The empty entries of era 2 point at its Version record, which does not start the file.
    data, _ = _file(Group(1), Group(2, empty_at=0))
    assert check_era_boundary("minimal", data, data, CONFIG, current_index=1) is True
    other, _ = _file(Group(1), Group(2, empty_at=0, roots=[bytes(32)] * SLOTS_PER_ERA))
    assert check_era_boundary("minimal", other, other, CONFIG, current_index=1) is False


def test_boundary_uses_the_groups_at_the_given_positions() -> None:
    # File order need not be era order. The block at slot 64 has its own root.
    data, _ = _file(Group(2, [_block(64)]), Group(0), Group(1))
    # Slot zero has no preceding root to compare.
    assert (
        check_era_boundary("minimal", data, data, CONFIG, previous_index=1, current_index=2) is True
    )
    assert (
        check_era_boundary("minimal", data, data, CONFIG, previous_index=2, current_index=0) is True
    )
    assert (
        check_era_boundary("minimal", data, data, CONFIG, previous_index=1, current_index=0)
        is False
    )
    assert (
        check_era_boundary("minimal", data, data, CONFIG, previous_index=2, current_index=1)
        is False
    )


def test_boundary_rejects_an_absent_group_or_a_bad_file() -> None:
    data, _ = _file(Group(1))
    # An absent group is a bad argument, with code 0.
    with raises(EraError, "previous group index out of range") as info:
        check_era_boundary("minimal", data, data, CONFIG, previous_index=1)
    assert info.value.code == 0
    with raises(EraError, "current group index out of range") as info:
        check_era_boundary("minimal", data, data, CONFIG, current_index=1)
    assert info.value.code == 0
    # The C converter rejects a negative index before Lean runs.
    with raises(ValueError, "cannot pass a negative int to Lean"):
        check_era_boundary("minimal", data, data, CONFIG, previous_index=-1)
    # A bad file has the code of its fault, 1 for an e2store fault.
    fault = _error("e2store (EthLib.Serialization.E2store.E2storeError.noVersion none)")
    with raises(EraError, fault) as info:
        check_era_boundary("minimal", b"", data, CONFIG)
    assert info.value.code == 1
    with raises(EraError, fault) as info:
        check_era_boundary("minimal", data, b"", CONFIG)
    assert info.value.code == 1


def test_other_records_are_kept() -> None:
    others = [(UNKNOWN, b"x"), (0x0000, b"")]
    (group,) = _decode(_file(Group(1, [_block(1)], others=others))[0]).groups
    assert group.others == tuple(others)


def test_truncated_file_is_rejected() -> None:
    data, _ = _file(Group(0))
    # The last record, a slot index of one entry, has 24 bytes of data after its 8-byte header.
    last = len(data) - 32
    fault = f"truncatedData {last} 24 {len(data) - 1}"
    with raises(EraError, _error(f"e2store (EthLib.Serialization.E2store.E2storeError.{fault})")):
        _decode(data[:-1])


def test_group_without_state_is_rejected() -> None:
    data = _record(VERSION, b"") + _record(SLOT_INDEX, _index(0, [0]))
    with raises(EraError, _error(f"noState (some {SLOT_INDEX})")):
        _decode(data)


def test_million_groups_are_read() -> None:
    # Each Version record starts a group, and the decoder splits them all without deep recursion.
    with raises(EraError, _error("noState none")):
        _decode(_record(VERSION, b"") * 1_000_000)


def test_group_without_state_index_is_rejected() -> None:
    # The last 32 bytes are the whole state index, so the state ends the group.
    data, _ = _file(Group(0))
    with raises(EraError, _error("noStateIndex none")):
        _decode(data[: len(data) - 32])


def test_record_of_the_era_document_among_the_others_is_rejected() -> None:
    with raises(EraError, _error("misplacedRecord 256")):
        _decode(_file(Group(0, others=[(BLOCK, b"")]))[0])


@pytest.mark.parametrize("shift", [-1, 8])
def test_state_index_off_the_state_is_rejected(shift: int) -> None:
    # The state record follows the Version record, at position 8.
    with raises(EraError, _error(f"stateIndex 1 (some {8 + shift}) 8")):
        _decode(_file(Group(0, state_offset_shift=shift))[0])


def test_state_that_is_not_framed_is_rejected() -> None:
    data = _record(VERSION, b"") + _record(STATE, b"\x00")
    data += _record(SLOT_INDEX, _index(0, [-(len(data) - 8)]))
    with raises(
        EraError,
        _error("frame 0 (EthLib.Networking.Snappy.FrameError.missingStreamIdentifier (some 0))"),
    ):
        _decode(data)


def test_block_that_does_not_decode_is_rejected() -> None:
    block = _block(1)
    broken = dataclasses.replace(block, data=block.data[:50])
    with raises(EraError, _error("ssz 1 (EthLib.Serialization.Ssz.Err.scopeTooSmall 100 50)")):
        _decode(_file(Group(1, [broken]))[0])


def test_state_off_the_last_slot_of_an_era_is_rejected() -> None:
    with raises(EraError, _error("stateSlot 65")):
        _decode(_file(Group(1, state_index_start=65))[0])


def test_state_of_the_wrong_fork_version_is_rejected() -> None:
    with raises(EraError, _error("forkVersion 64")):
        _decode(_file(Group(1, version=bytes([0, 0, 0, 1])))[0])


def test_genesis_group_with_a_block_is_rejected() -> None:
    with raises(EraError, _error("genesisBlocks 1 false")):
        _decode(_file(Group(0, [_block(0)]))[0])


def test_genesis_group_with_a_block_index_is_rejected() -> None:
    data = _record(VERSION, b"")
    data += _record(STATE, snappy.encode_frames(_state(0, [])[1]))
    data += _record(SLOT_INDEX, _index(0, [0]))
    data += _record(SLOT_INDEX, _index(0, [-(len(data) - 8)]))
    with raises(EraError, _error("genesisBlocks 0 true")):
        _decode(data)


def test_group_without_block_index_is_rejected() -> None:
    with raises(EraError, _error("noBlockIndex 1")):
        _decode(_file(Group(1, drop_block_index=True))[0])


def test_block_index_of_another_era_is_rejected() -> None:
    with raises(EraError, _error(f"blockIndexRange 1 {SLOTS_PER_ERA} 0 {SLOTS_PER_ERA}")):
        _decode(_file(Group(1, block_start_shift=1))[0])


@pytest.mark.parametrize("shift", [-1, 1])
def test_offset_off_its_block_is_rejected(shift: int) -> None:
    blocks = [_block(slot) for slot in ERA_1_BLOCKS]
    with raises(EraError, _error("blockOffset 5")):
        _decode(_file(Group(1, blocks, shift={5: shift}))[0])


def test_block_out_of_slot_order_is_rejected() -> None:
    blocks = [_block(2), _block(1)]
    with raises(EraError, _error("blockOffset 1")):
        _decode(_file(Group(1, blocks))[0])


def test_block_that_no_slot_points_at_is_rejected() -> None:
    blocks = [_block(1), _block(2)]
    # The second block record follows the Version record and the first block record.
    position = 8 + len(_record(BLOCK, snappy.encode_frames(blocks[0].data)))
    with raises(EraError, _error(f"unindexedBlock {position}")):
        _decode(_file(Group(1, blocks, unindexed={2}))[0])


def test_block_of_another_slot_is_rejected() -> None:
    block = _block(2, slot_field=3)
    with raises(EraError, _error("blockSlot 2")):
        _decode(_file(Group(1, [block]))[0])


def test_block_of_another_root_is_rejected() -> None:
    blocks = [_block(1), _block(2)]
    roots = _roots(0, blocks)
    roots[2] = bytes([0xBB]) * 32
    with raises(EraError, _error("blockRoot 2")):
        _decode(_file(Group(1, blocks, roots=roots))[0])


@pytest.mark.parametrize("empty_at", [None, 0])
def test_empty_slot_with_a_new_root_is_rejected(empty_at: int | None) -> None:
    blocks = [_block(1)]
    roots = _roots(0, blocks)
    roots[3] = bytes([0xBB]) * 32
    with raises(EraError, _error("emptySlot 3")):
        _decode(_file(Group(1, blocks, roots=roots, empty_at=empty_at))[0])


def test_empty_slot_of_a_later_group_with_a_new_root_is_rejected() -> None:
    blocks = [_block(100)]
    roots = _roots(64, blocks)
    roots[40] = bytes([0xBB]) * 32
    with raises(EraError, _error("emptySlot 104")):
        _decode(_file(Group(1), Group(2, blocks, roots=roots, empty_at=0))[0])


def test_empty_slots_that_point_at_the_version_record_are_read() -> None:
    # The published era files write an empty slot as minus the position of the index.
    # Slot 0, the first of era 1, is empty too.
    blocks = [_block(slot) for slot in ERA_1_BLOCKS]
    (group,) = _decode(_file(Group(1, blocks, empty_at=0))[0]).groups
    assert [b.slot for b in group.blocks] == ERA_1_BLOCKS


def test_empty_slot_that_points_past_the_version_record_is_rejected() -> None:
    # Slot 0 is empty, and its entry points one byte into the Version record.
    blocks = [_block(slot) for slot in ERA_1_BLOCKS]
    with raises(EraError, _error("blockOffset 0")):
        _decode(_file(Group(1, blocks, empty_at=1))[0])


def test_two_published_files_read_after_one_another() -> None:
    # Each file points its empty slots at its own start, which is its Version record.
    first, _ = _file(Group(1, [_block(slot) for slot in ERA_1_BLOCKS], empty_at=0))
    second, _ = _file(Group(2, [_block(slot) for slot in ERA_2_BLOCKS], empty_at=0))
    groups = _decode(first + second).groups
    assert [[b.slot for b in group.blocks] for group in groups] == [ERA_1_BLOCKS, ERA_2_BLOCKS]


def test_empty_slot_of_a_later_group_that_points_at_the_start_of_the_file_is_rejected() -> None:
    # The second group starts after the first, so the start of the file is no record of it.
    first, _ = _group(Group(1), 0)
    data, _ = _file(Group(1), Group(2, [_block(100)], empty_at=-len(first)))
    with raises(EraError, _error("blockOffset 64")):
        _decode(data)


def _phase0_mainnet_state(slot: int, block_roots: list[bytes]) -> bytes:
    """A Phase 0 state of the mainnet preset at the slot, with the block roots and empty lists."""
    # The fixed part, field by field: genesis time and root, slot, fork, latest block header.
    fixed = bytes(8 + 32) + slot.to_bytes(8, "little") + bytes(16) + bytes(112)
    # Block roots, state roots, historical roots, eth1 data, its votes, the deposit index.
    # Then validators and balances; each list is an offset, written as None here.
    roots = b"".join(block_roots) + bytes(32 * MAINNET_SLOTS_PER_ERA)
    rest = [roots, None, bytes(72), None, bytes(8), None, None]
    # Randao mixes (65536 of them), slashings, the two attestation lists (offsets).
    rest += [bytes(32 * 65536), bytes(8 * MAINNET_EPOCHS_PER_SLASHINGS_VECTOR), None, None]
    # Justification bits and the three checkpoints.
    rest += [bytes(1), bytes(3 * 40)]
    size = len(fixed) + sum(4 if part is None else len(part) for part in rest)
    # Every list is empty, so each offset is the end of the fixed part.
    offset = size.to_bytes(4, "little")
    return fixed + b"".join(offset if part is None else part for part in rest)


def test_mainnet_pattern_of_empty_slots_is_read() -> None:
    # Era 15 of mainnet: the blocks of slots 114688 to 122879 and the state at slot 122880.
    first = 14 * MAINNET_SLOTS_PER_ERA
    slot = first + MAINNET_SLOTS_PER_ERA
    empty = {first + i for i in MAINNET_ERA_15_EMPTY}
    # The Phase 0 body has the same limits in the minimal and mainnet presets, so one vector serves.
    body, body_root = _vector("phase0", "BeaconBlockBody")
    full = [s for s in range(first, slot) if s not in empty]
    blocks = [_signed_block(s, "phase0", body, body_root) for s in full]
    by_slot = {block.slot: block.root for block in blocks}
    root = bytes([0xAA]) * 32
    roots: list[bytes] = []
    for s in range(first, slot):
        root = by_slot.get(s, root)
        roots.append(root)
    data, starts = bytearray(_record(VERSION, b"")), {}
    for block in blocks:
        starts[block.slot] = len(data)
        data += _record(BLOCK, snappy.encode_frames(block.data))
    state_at = len(data)
    data += _record(STATE, snappy.encode_frames(_phase0_mainnet_state(slot, roots)))
    index_at = len(data)
    # Each empty slot is minus the position of the index, as in the published file.
    offsets = [starts[s] - index_at if s in starts else -index_at for s in range(first, slot)]
    data += _record(SLOT_INDEX, _index(first, offsets))
    data += _record(SLOT_INDEX, _index(slot, [state_at - len(data)]))
    era = decode_era("mainnet", bytes(data))
    (group,) = era.groups
    assert (len(empty), first in empty, group.era, group.state_fork) == (98, True, 15, "phase0")
    assert [b.slot for b in group.blocks] == full


def test_empty_file_is_rejected() -> None:
    fault = "e2store (EthLib.Serialization.E2store.E2storeError.noVersion none)"
    with raises(EraError, _error(fault)):
        _decode(b"")


def test_empty_group_is_rejected() -> None:
    with raises(EraError, _error("noState none")):
        _decode(_record(VERSION, b""))


def test_state_with_its_index_off_the_end_of_an_era_is_rejected() -> None:
    # The state and both indices agree on slot 65, which ends no era.
    with raises(EraError, _error("stateSlot 65")):
        _decode(_file(Group(1, slot_shift=1))[0])


def test_state_index_of_two_entries_is_rejected() -> None:
    data = _record(VERSION, b"") + _record(STATE, snappy.encode_frames(_state(0, [])[1]))
    data += _record(SLOT_INDEX, _index(0, [-(len(data) - 8), 0]))
    with raises(EraError, _error("stateIndex 2 (some 8) 8")):
        _decode(data)


def test_state_that_does_not_decode_is_rejected() -> None:
    data = _record(VERSION, b"") + _record(STATE, snappy.encode_frames(b"\x00"))
    data += _record(SLOT_INDEX, _index(0, [-(len(data) - 8)]))
    with raises(EraError, _error("ssz 0 (EthLib.Serialization.Ssz.Err.scopeTooSmall 7057 1)")):
        _decode(data)


def test_index_of_the_wrong_size_is_rejected() -> None:
    data = _record(VERSION, b"") + _record(STATE, snappy.encode_frames(_state(0, [])[1]))
    data += _record(SLOT_INDEX, _index(0, [-(len(data) - 8)])[:-1])
    # An index of one entry has 24 bytes, and this one lost its last byte.
    fault = "e2store (EthLib.Serialization.E2store.E2storeError.indexSize 23)"
    with raises(EraError, _error(fault)):
        _decode(data)


def test_block_index_of_more_entries_than_slots_is_rejected() -> None:
    with raises(EraError, _error(f"blockIndexRange 0 {SLOTS_PER_ERA + 1} 0 {SLOTS_PER_ERA}")):
        _decode(_file(Group(1, extra_entries=1))[0])


def test_entry_without_a_block_record_left_is_rejected() -> None:
    with raises(EraError, _error("blockOffset 3")):
        _decode(_file(Group(1, [_block(1)], phantom={3}))[0])


def test_later_group_of_the_highest_era_names_the_file() -> None:
    first, second = bytes([0x11]) * 32, bytes([0x22]) * 32
    data, _ = _file(Group(1, historical_root=first), Group(1, historical_root=second))
    assert _decode(data).name == f"minimal-00001-{second[:4].hex()}.era"


def test_unknown_preset_is_rejected() -> None:
    with raises(EraError, "no preset is named nonet"):
        decode_era("nonet", b"")
