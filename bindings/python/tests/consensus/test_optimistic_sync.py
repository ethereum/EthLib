"""The optimistic sync of Bellatrix and Gloas against blocks built in the test or from vectors."""

import struct
from collections.abc import Sequence
from pathlib import Path

import pytest
from ruamel.yaml import YAML

from ethlib import consensus
from ethlib.networking import snappy
from json_values import as_object, as_str
from raising import raises

from .test_data_column import replacements

ERROR = consensus.ForkChoiceError
FORK = "bellatrix"
ZERO = bytes(32)

# The mainnet sizes of the fixed part of a Bellatrix payload, body and block.
PAYLOAD_FIXED = 32 + 20 + 32 + 32 + 256 + 32 + 8 * 4 + 4 + 32 + 32 + 4
BODY_FIXED = 96 + 72 + 32 + 5 * 4 + 64 + 96 + 4
BLOCK_FIXED = 8 + 8 + 32 + 32 + 4


def payload(block_number: int) -> bytes:
    """A payload whose fields are zero but its block number; number 0 gives the empty payload."""
    return (
        bytes(32 + 20 + 32 + 32 + 256 + 32)
        + struct.pack("<QQQQ", block_number, 0, 0, 0)
        + struct.pack("<I", PAYLOAD_FIXED)
        + bytes(32 + 32)
        + struct.pack("<I", PAYLOAD_FIXED)
    )


def block(slot: int, parent: bytes, block_number: int = 0) -> bytes:
    """A mainnet Bellatrix block of a slot on a parent, with an empty body but its payload."""
    body = bytes(96 + 72 + 32) + struct.pack("<I", BODY_FIXED) * 5 + bytes(64 + 96)
    body += struct.pack("<I", BODY_FIXED) + payload(block_number)
    head = struct.pack("<QQ", slot, 0) + parent + bytes(32) + struct.pack("<I", BLOCK_FIXED)
    return head + body


def root(data: bytes) -> bytes:
    """The root of a block, from the SSZ export, which also checks that the bytes decode."""
    found, again = consensus.ssz_static("mainnet", FORK, "BeaconBlock", data)
    assert again == data
    return found


# A genesis block g without payload, then a with a payload and b on it, and c on g.
G = block(1, ZERO)
A = block(2, root(G), 1)
B = block(3, root(A), 2)
C = block(3, root(G))
BLOCKS = [G, A, B, C]
RG, RA, RB, RC = (root(x) for x in BLOCKS)


def test_execution_block():
    assert not consensus.is_execution_block("mainnet", FORK, G)
    assert consensus.is_execution_block("mainnet", FORK, A)


@pytest.mark.parametrize(
    ("current_slot", "candidate", "expected"),
    [
        # The parent carries a payload, so the slot of the clock does not matter.
        (3, B, True),
        # The parent carries none: the block needs a slot at least 128 slots ago.
        (3 + 127, C, False),
        (3 + 128, C, True),
    ],
    ids=["parent payload", "too early", "far enough"],
)
def test_optimistic_candidate(current_slot: int, candidate: bytes, expected: bool):
    got = consensus.is_optimistic_candidate_block("mainnet", FORK, BLOCKS, current_slot, candidate)
    assert got is expected


def test_optimistic_candidate_with_another_number_of_slots():
    assert consensus.is_optimistic_candidate_block("mainnet", FORK, BLOCKS, 5, C, safe_slots=2)


@pytest.mark.parametrize(
    ("candidate", "code", "message"),
    [
        (
            block(3, bytes([7]) * 32),
            2,
            f"optimistic sync: no known block has root 0x{'07' * 32}",
        ),
        (
            block(2**64 - 1, RG),
            7,
            "optimistic sync: arithmetic: EthLib.Base.ArithError.overflow",
        ),
    ],
    ids=["unknown parent", "overflow"],
)
def test_optimistic_candidate_rejected(candidate: bytes, code: int, message: str):
    with raises(ERROR, message) as info:
        consensus.is_optimistic_candidate_block("mainnet", FORK, BLOCKS, 0, candidate)
    assert info.value.code == code


@pytest.mark.parametrize(
    ("optimistic", "start", "expected"),
    [
        ([RA, RB], RB, RG),
        ([RA, RB], RG, RG),
        ([RA], RB, RB),
        # The walk stops at a block whose parent root is zero, optimistic or not.
        ([RG, RA, RB], RB, RG),
    ],
    ids=["two optimistic", "verified", "head verified", "genesis"],
)
def test_latest_verified_ancestor(optimistic: list[bytes], start: bytes, expected: bytes):
    # Before Gloas the walk keeps the status of the node, pending by default.
    got = consensus.latest_verified_ancestor("mainnet", FORK, BLOCKS, optimistic, start)
    assert got == (expected, 2)


def test_latest_verified_ancestor_rejected():
    orphan = block(4, bytes([7]) * 32)
    with raises(ERROR, f"optimistic sync: no known block has root 0x{'09' * 32}") as info:
        consensus.latest_verified_ancestor("mainnet", FORK, BLOCKS, [], bytes([9]) * 32)
    assert info.value.code == 2
    with raises(ERROR, f"optimistic sync: no known block has root 0x{'07' * 32}") as info:
        consensus.latest_verified_ancestor("mainnet", FORK, [orphan], [root(orphan)], root(orphan))
    assert info.value.code == 2


@pytest.mark.parametrize(
    ("valid", "expected"), [(RB, [RC]), (RA, [RB, RC]), (RC, [RA, RB])], ids=["b", "a", "c"]
)
def test_valid_payload(valid: bytes, expected: list[bytes]):
    # The block and its ancestors leave the set.
    assert consensus.on_valid_payload("mainnet", FORK, BLOCKS, [RA, RB, RC], valid) == expected


@pytest.mark.parametrize(
    ("first", "expected"),
    [(RA, [RC]), (RB, [RA, RC]), (bytes([9]) * 32, [RA, RB, RC])],
    ids=["a", "b", "unknown"],
)
def test_invalidated_payload(first: bytes, expected: list[bytes]):
    # The first invalid block and its descendants leave the set.
    assert (
        consensus.on_invalidated_payload("mainnet", FORK, BLOCKS, [RA, RB, RC], first) == expected
    )


def test_transitions_rejected():
    lower = block(1, RB)
    message = f"optimistic sync: the block 0x{root(lower).hex()} has a parent at no lower slot"
    with raises(ERROR, message) as info:
        consensus.on_valid_payload("mainnet", FORK, [*BLOCKS, lower], [], root(lower))
    assert info.value.code == 6
    with raises(ERROR, f"optimistic sync: no known block has root 0x{'09' * 32}") as info:
        consensus.on_invalidated_payload("mainnet", FORK, BLOCKS, [bytes([9]) * 32], RA)
    assert info.value.code == 2


# A Gloas block of the minimal preset, from the consensus-specs vectors of tests/sources.toml.
GLOAS_FORK = "glamsterdam"
GLOAS_ANCHOR = snappy.decompress(
    (
        Path(__file__).resolve().parents[4]
        / "tests/consensus/fork_choice/minimal/gloas/fork_choice/on_block/pyspec_tests"
        / "on_block_parent_full_accepts_verified_payload/anchor_block.ssz_snappy"
    ).read_bytes()
)

# The Gloas body of the minimal preset: where the offset of the signed bid sits in its fixed part.
# Before it come the randao reveal, the eth1 data, the graffiti and five offsets.
# Then the sync aggregate of 4 + 96 bytes for 32 members, and the offset of the credential changes.
BID_OFFSET = 96 + 72 + 32 + 5 * 4 + 4 + 96 + 4
# A signed bid starts with the offset of its message and the signature.
BID_MESSAGE = 4 + 96


def gloas_block(slot: int, parent: bytes, parent_hash: int, block_hash: int) -> bytes:
    """A minimal Gloas block of a slot on a parent, whose bid names two block hashes."""
    data = bytearray(GLOAS_ANCHOR)
    data[0:8] = struct.pack("<Q", slot)
    data[16:48] = parent
    body = struct.unpack_from("<I", data, 8 + 8 + 32 + 32)[0]
    bid = body + struct.unpack_from("<I", data, body + BID_OFFSET)[0] + BID_MESSAGE
    assert struct.unpack_from("<I", data, bid - BID_MESSAGE)[0] == BID_MESSAGE
    # The bid holds the parent block hash, the parent block root, then the block hash.
    # Its other fields keep the values of the anchor, which no rule under test reads.
    data[bid : bid + 32] = bytes([parent_hash]) * 32
    data[bid + 64 : bid + 96] = bytes([block_hash]) * 32
    return bytes(data)


def gloas_root(data: bytes) -> bytes:
    """The root of a minimal Gloas block, which also checks that the bytes decode."""
    found, again = consensus.ssz_static("minimal", GLOAS_FORK, "BeaconBlock", data)
    assert again == data
    return found


# The block g names hash 1; a builds on its payload, and names hash 2.
# Then b builds on a without its payload, so on hash 1, and c builds on the payload of b.
# The block z names the zero hash; the late candidates below build on it.
GLOAS_G = gloas_block(1, ZERO, 0, 1)
GLOAS_A = gloas_block(2, gloas_root(GLOAS_G), 1, 2)
GLOAS_B = gloas_block(3, gloas_root(GLOAS_A), 1, 3)
GLOAS_C = gloas_block(4, gloas_root(GLOAS_B), 3, 4)
GLOAS_Z = gloas_block(1, ZERO, 0, 0)
GLOAS_BLOCKS = [GLOAS_G, GLOAS_A, GLOAS_B, GLOAS_C, GLOAS_Z]
GG, GA, GB, GC, GZ = (gloas_root(x) for x in GLOAS_BLOCKS)


def test_gloas_execution_block():
    assert consensus.is_execution_block("minimal", GLOAS_FORK, GLOAS_G)
    assert not consensus.is_execution_block("minimal", GLOAS_FORK, GLOAS_Z)


@pytest.mark.parametrize(
    ("current_slot", "candidate", "expected"),
    [
        # The bid of the parent names a payload, so the block is a candidate at once.
        (2, gloas_block(2, GG, 1, 5), True),
        # The bid of the parent names the zero hash: the block waits 128 slots.
        (2 + 127, gloas_block(2, GZ, 0, 5), False),
        (2 + 128, gloas_block(2, GZ, 0, 5), True),
    ],
    ids=["parent payload", "too early", "far enough"],
)
def test_gloas_optimistic_candidate(current_slot: int, candidate: bytes, expected: bool):
    got = consensus.is_optimistic_candidate_block(
        "minimal", GLOAS_FORK, GLOAS_BLOCKS, current_slot, candidate
    )
    assert got is expected


@pytest.mark.parametrize(
    ("valid", "expected"),
    [
        # The payload of c builds on those of b and g, and not on the payload of a.
        (GC, [GA]),
        (GB, [GA, GC]),
        (GA, [GB, GC]),
    ],
    ids=["c", "b", "a"],
)
def test_gloas_valid_payload(valid: bytes, expected: list[bytes]):
    optimistic = [GG, GA, GB, GC]
    got = consensus.on_valid_payload("minimal", GLOAS_FORK, GLOAS_BLOCKS, optimistic, valid)
    assert got == expected


@pytest.mark.parametrize(
    ("first", "expected"),
    [
        # The blocks b and c descend from a, but their payloads do not build on its payload.
        (GA, [GG, GB, GC]),
        (GB, [GG, GA]),
        (GG, []),
    ],
    ids=["a", "b", "g"],
)
def test_gloas_invalidated_payload(first: bytes, expected: list[bytes]):
    optimistic = [GG, GA, GB, GC]
    got = consensus.on_invalidated_payload("minimal", GLOAS_FORK, GLOAS_BLOCKS, optimistic, first)
    assert got == expected


def test_gloas_shared_invalid_payload():
    # Gloas optimistic sync, v1.7.4, "How to optimistically import payloads".
    # A second block on g bids for hash 3, so it shares the payload of b under another root.
    # Block c builds on the payload of b, and a block on the second one skips its payload.
    sibling = gloas_block(3, GG, 1, 3)
    other = gloas_root(sibling)
    skipped = gloas_block(4, other, 1, 5)
    independent = gloas_root(skipped)
    roots = [GG, GA, GB, GC, other, independent]
    for first in (GB, other):
        got = consensus.on_invalidated_payload(
            "minimal", GLOAS_FORK, [*GLOAS_BLOCKS, sibling, skipped], roots, first
        )
        assert got == [GG, GA, independent]


# The status of the payload of a block in the node, by its code.
EMPTY, FULL, PENDING = 0, 1, 2


@pytest.mark.parametrize(
    ("optimistic", "start", "status", "expected"),
    [
        # A full node whose payload is not optimistic is its own answer.
        ([GA], GC, FULL, (GC, FULL)),
        # A full node with an optimistic payload reads as pending, which reads the payload of b.
        ([GA, GC], GC, FULL, (GC, PENDING)),
        # An empty node of c builds on the payload of b, which is not optimistic.
        ([GA], GC, EMPTY, (GC, EMPTY)),
        ([], GC, PENDING, (GC, PENDING)),
        # The payload of b is optimistic, so the walk climbs to the full node of b.
        # That node reads as pending, and b builds on the payload of g, which is verified.
        ([GB, GC], GC, FULL, (GB, PENDING)),
        ([GB], GC, EMPTY, (GB, PENDING)),
    ],
    ids=["full verified", "full", "empty", "pending", "climb from full", "climb from empty"],
)
def test_gloas_latest_verified_ancestor(
    optimistic: list[bytes], start: bytes, status: int, expected: tuple[bytes, int]
):
    got = consensus.latest_verified_ancestor(
        "minimal", GLOAS_FORK, GLOAS_BLOCKS, optimistic, start, payload_status=status
    )
    assert got == expected


@pytest.mark.parametrize(
    ("optimistic", "start", "status", "expected"),
    [
        # The payloads of c, b and g are optimistic: b builds on g past the empty node of a.
        ([GG, GB, GC], GC, FULL, (GG, PENDING)),
        ([GB, GG], GC, EMPTY, (GG, PENDING)),
        # A node of the genesis block that builds on a verified payload ends the walk as it is.
        ([], GG, EMPTY, (GG, EMPTY)),
        # An optimistic node of the genesis block ends it as the pending node of its block.
        # The block z names the zero hash, which g builds on.
        ([GZ], GG, EMPTY, (GG, PENDING)),
        ([GZ], GG, PENDING, (GG, PENDING)),
        ([GG, GZ], GG, FULL, (GG, PENDING)),
    ],
    ids=[
        "all optimistic",
        "climb to genesis",
        "genesis",
        "optimistic empty genesis",
        "optimistic pending genesis",
        "optimistic full genesis",
    ],
)
def test_gloas_latest_verified_ancestor_genesis(
    optimistic: list[bytes], start: bytes, status: int, expected: tuple[bytes, int]
):
    # The walk stops at a node of the genesis block, whose parent root is zero.
    got = consensus.latest_verified_ancestor(
        "minimal", GLOAS_FORK, GLOAS_BLOCKS, optimistic, start, payload_status=status
    )
    assert got == expected


RESTRICTED = [0, 1, 5, 6, 7, 8, 9]


@pytest.mark.parametrize("kind", range(17))
def test_restricted_domains(kind: int):
    expected = kind in RESTRICTED
    assert consensus.is_optimistic_restricted_domain(bytes([kind, 0, 0, 0])) is expected


def test_restricted_domain_of_another_length():
    with raises(ERROR, "a domain type is 4 bytes, not 3") as info:
        consensus.is_optimistic_restricted_domain(bytes(3))
    assert info.value.code == 0


# A case of the consensus-specs optimistic sync vectors, pinned in tests/sources.toml.
SYNC_CASE = (
    Path(__file__).resolve().parents[4]
    / "tests/consensus/fork_choice/minimal/bellatrix/sync/optimistic/pyspec_tests"
    / "from_syncing_to_invalid"
)


def _case_file(name: str) -> bytes:
    """The SSZ bytes of a file of the case, without the Snappy framing."""
    return snappy.decompress((SYNC_CASE / f"{name}.ssz_snappy").read_bytes())


def _case_steps() -> list[consensus.ForkChoiceStep]:
    """The ticks, blocks and payload verdicts of the case, as fork choice steps."""
    steps: list[consensus.ForkChoiceStep] = []
    for step in YAML(typ="safe").load((SYNC_CASE / "steps.yaml").read_text()):
        if "tick" in step:
            steps.append(("tick", step["tick"]))
        elif "block" in step:
            steps.append(("block", _case_file(step["block"])))
        elif "payload_status" in step:
            status = step["payload_status"]
            latest = status["latest_valid_hash"]
            steps.append(("payload", (status["status"], latest and bytes.fromhex(latest[2:]))))
        elif "checks" not in step:
            raise ValueError(f"no runner for the step {step}")
    return steps


def _signed(block: bytes) -> bytes:
    """A signed block in SSZ: the offset of the block, a zero signature, then the block."""
    return struct.pack("<I", 4 + 96) + bytes(96) + block


def _optimistic_node(
    steps: Sequence[consensus.ForkChoiceStep], roots: list[bytes], head: bytes
) -> bool:
    """Whether the node of the case is optimistic after the steps."""
    anchor_state, anchor_block = _case_file("anchor_state"), _case_file("anchor_block")
    return consensus.is_optimistic_node(
        "minimal", FORK, anchor_state, anchor_block, steps, roots, head, verify=False
    )


# A head root of the node; only its membership in the optimistic roots matters.
HEAD = bytes([1]) * 32


def test_optimistic_head_makes_an_optimistic_node():
    assert _optimistic_node([], [HEAD], HEAD) is True
    assert _optimistic_node(_case_steps(), [HEAD], HEAD) is True


def test_viable_branch_left():
    # After the case, the invalid blocks left the store and a valid branch remains.
    assert _optimistic_node(_case_steps(), [], ZERO) is False
    assert _optimistic_node([], [HEAD], ZERO) is False


def test_nothing_invalidated():
    # Without an invalid verdict, no block was dropped, so the second case cannot hold.
    steps = [step for step in _case_steps() if step[0] != "payload"]
    assert _optimistic_node(steps, [], ZERO) is False


def test_no_viable_branch_once_the_justified_block_is_invalid():
    # A verdict without a latest valid hash drops the anchor, which is the justified block.
    # Every descendant goes with it, so no branch is left.
    # No vector empties the tree while the justified block stays.
    # The theorem on the filtered tree covers that way.
    anchor = _signed(_case_file("anchor_block"))
    steps: list[consensus.ForkChoiceStep] = [
        *_case_steps(),
        ("payload", ("INVALID", None)),
        ("block", anchor),
    ]
    assert _optimistic_node(steps, [], ZERO) is True


_EXPORTS = [
    lambda fork, data: consensus.is_execution_block("mainnet", fork, data),
    lambda fork, data: consensus.is_optimistic_candidate_block("mainnet", fork, [data], 0, data),
    lambda fork, data: consensus.latest_verified_ancestor("mainnet", fork, [data], [], ZERO),
    lambda fork, data: consensus.on_valid_payload("mainnet", fork, [data], [], ZERO),
    lambda fork, data: consensus.on_invalidated_payload("mainnet", fork, [data], [], ZERO),
]
_IDS = ["execution", "candidate", "ancestor", "valid", "invalidated"]


@pytest.mark.parametrize("call", _EXPORTS, ids=_IDS)
@pytest.mark.parametrize("fork", ["phase0", "altair"])
def test_no_optimistic_sync_before_bellatrix(call, fork: str):
    with raises(ERROR, f"no optimistic sync at {fork}") as info:
        call(fork, G)
    assert info.value.code == 0


@pytest.mark.parametrize("fork", ["phase0", "altair"])
def test_no_optimistic_node_before_bellatrix(fork: str):
    with raises(ERROR, f"no optimistic sync at {fork}") as info:
        consensus.is_optimistic_node("minimal", fork, b"", b"", [], [], ZERO)
    assert info.value.code == 0


# A Gloas case of the consensus-specs vectors, pinned in tests/sources.toml.
# Its block 1 has its payload imported, and block 2 builds on that payload.
GLOAS_CASE = (
    Path(__file__).resolve().parents[4]
    / "tests/consensus/fork_choice/minimal/gloas/fork_choice/on_block/pyspec_tests"
    / "on_block_parent_full_accepts_verified_payload"
)
BLOCK_1 = bytes.fromhex("9e730e250edfb8e490bf2aa43d8b5d0b82203a624cfb72ac0fedc4cb4a91bdb3")
BLOCK_2 = bytes.fromhex("3e8ac25638193767a244f325d88d77cb796749ca03275e1fb4da4f91126c72fe")


# The configuration of the case: its blocks are from Gloas, by the epochs of their slots.
GLOAS_CONFIG = replacements(
    YAML(typ="safe").load((GLOAS_CASE / "config.yaml").read_text()), "minimal"
)


def _pinned_file(name: str) -> bytes:
    """The SSZ bytes of a file of the pinned case, without the Snappy framing."""
    return snappy.decompress((GLOAS_CASE / f"{name}.ssz_snappy").read_bytes())


def _pinned_steps() -> list[consensus.ForkChoiceStep]:
    """The ticks, blocks and payloads of the pinned case, as fork choice steps."""
    steps: list[consensus.ForkChoiceStep] = []
    for step in YAML(typ="safe").load((GLOAS_CASE / "steps.yaml").read_text()):
        if "tick" in step:
            steps.append(("tick", step["tick"]))
        elif "block" in step:
            steps.append(("block", _pinned_file(step["block"])))
        elif "execution_payload" in step:
            steps.append(("execution_payload", _pinned_file(step["execution_payload"])))
        elif "checks" not in step:
            raise ValueError(f"no runner for the step {step}")
    return steps


def _gloas_optimistic_node(roots: list[bytes], status: int, head: bytes = BLOCK_2) -> bool:
    """Whether the node of the Gloas case is optimistic, with block 2 as its head by default."""
    return consensus.is_optimistic_node(
        "minimal",
        GLOAS_FORK,
        _pinned_file("anchor_state"),
        _pinned_file("anchor_block"),
        _pinned_steps(),
        roots,
        head,
        verify=False,
        config=GLOAS_CONFIG,
        head_payload_status=status,
    )


@pytest.mark.parametrize(
    ("roots", "status"),
    [
        # A full head reads the payload of its block.
        ([BLOCK_2], FULL),
        # An empty or pending head reads the payload that its block builds on, that of block 1.
        ([BLOCK_1], EMPTY),
        ([BLOCK_1], PENDING),
    ],
    ids=["full", "empty", "pending"],
)
def test_gloas_optimistic_head(roots: list[bytes], status: int):
    assert _gloas_optimistic_node(roots, status) is True


@pytest.mark.parametrize(
    ("roots", "status"),
    [([BLOCK_1], FULL), ([BLOCK_2], EMPTY), ([BLOCK_2], PENDING)],
    ids=["full", "empty", "pending"],
)
def test_gloas_head_not_optimistic(roots: list[bytes], status: int):
    # No payload was found invalid, so the second case cannot hold.
    assert _gloas_optimistic_node(roots, status) is False


# The signed envelope of block 1, whose payload block 2 builds on.
GLOAS_ENVELOPE_1 = _pinned_file(
    "execution_payload_envelope_0xa317ae13e173dde4c61a04b8e74b95a3f897a3d7b581ddaf820a777d0f6cc05f"
)


def _envelope_parent_hash(signed: bytes) -> bytes:
    """The parent hash of the payload of a signed envelope: the hash its block builds on."""
    (message,) = struct.unpack_from("<I", signed)
    (payload,) = struct.unpack_from("<I", signed, message)
    return signed[message + payload : message + payload + 32]


def _gloas_invalid_steps(latest_valid_hash: bytes | None) -> list[consensus.ForkChoiceStep]:
    """The steps of the case, then the envelope of block 1 again with an invalid verdict."""
    return [
        *_pinned_steps(),
        ("payload", ("INVALID", latest_valid_hash)),
        ("execution_payload", GLOAS_ENVELOPE_1),
    ]


# Block 1 builds on the anchor, whose parent the store lacks.
# A hash naming the payload under block 1 is found from block 1's bid alone.
@pytest.mark.parametrize(
    "latest_valid_hash",
    [None, _envelope_parent_hash(GLOAS_ENVELOPE_1)],
    ids=["no hash", "parent hash"],
)
def test_gloas_invalid_envelope_removal(latest_valid_hash: bytes | None):
    reads = consensus.fork_choice(
        "minimal",
        GLOAS_FORK,
        _pinned_file("anchor_state"),
        _pinned_file("anchor_block"),
        [*_gloas_invalid_steps(latest_valid_hash), ("checks", False)],
        verify=False,
    )
    # Even a repeated import with no hash rejects only the envelope.
    (error,) = reads[-2]
    assert isinstance(error, ERROR) and "invalidExecutionPayload" in str(error)
    read = reads[-1][0]
    assert isinstance(read, dict)
    assert consensus.is_store_read(read)
    if latest_valid_hash is None:
        assert read["head"] == {"slot": 2, "root": BLOCK_2, "payload_status": EMPTY}
    else:
        # Block 2 left with the payload of block 1.
        assert read["head"] == {"slot": 1, "root": BLOCK_1, "payload_status": EMPTY}


# The offset of the block hash in the fixed part of a Gloas payload.
BLOCK_HASH_OFFSET = 32 + 20 + 32 + 32 + 256 + 32 + 8 * 4 + 4 + 32


def _envelope_block_hash(signed: bytes) -> bytes:
    """The block hash of the payload of a signed envelope."""
    (message,) = struct.unpack_from("<I", signed)
    (payload,) = struct.unpack_from("<I", signed, message)
    start = message + payload + BLOCK_HASH_OFFSET
    return signed[start : start + 32]


def test_gloas_hash_of_the_payload_itself_removes_nothing():
    # The envelope fails, but the hash names its own payload as valid, so block 2 stays.
    # The hash of the payload differs from the hash that it builds on.
    reads = consensus.fork_choice(
        "minimal",
        GLOAS_FORK,
        _pinned_file("anchor_state"),
        _pinned_file("anchor_block"),
        [*_gloas_invalid_steps(_envelope_block_hash(GLOAS_ENVELOPE_1)), ("checks", False)],
        verify=False,
    )
    read = reads[-1][0]
    assert isinstance(read, dict)
    assert consensus.is_store_read(read)
    assert read["head"] == {"slot": 2, "root": BLOCK_2, "payload_status": EMPTY}


@pytest.mark.parametrize(
    ("held", "latest"),
    [
        (False, None),
        (False, _envelope_parent_hash(GLOAS_ENVELOPE_1)),
        (True, None),
        (True, _envelope_parent_hash(GLOAS_ENVELOPE_1)),
    ],
    ids=["import-null", "import-parent", "repeat-null", "repeat-parent"],
)
def test_gloas_invalid_reply_on_another_branch(held: bool, latest: bytes | None):
    # Gloas optimistic sync, v1.7.4, "How to apply latestValidHash when payload status is INVALID".
    # Change only the graffiti of block 1 in the pinned case, then compute the new state root.
    # The two blocks commit to the same payload, and block 2 extends the original full node.
    state = _pinned_file("anchor_state")
    signed = consensus.api_json(
        "minimal", GLOAS_FORK, "SignedBeaconBlock", _pinned_file("block_0x" + BLOCK_1.hex())
    )
    message = as_object(signed, "message")
    as_object(message, "body")["graffiti"] = "0x" + "42" * 32
    block_ssz = consensus.api_ssz("minimal", GLOAS_FORK, "BeaconBlock", message)
    state_root = consensus.compute_new_state_root(
        "minimal", GLOAS_FORK, state, block_ssz, verify=False, config=GLOAS_CONFIG
    )
    message["state_root"] = "0x" + state_root.hex()
    sibling = consensus.api_ssz("minimal", GLOAS_FORK, "SignedBeaconBlock", signed)
    root = as_str(consensus.api_block_query("minimal", GLOAS_FORK, sibling, "root"), "data", "root")
    other = bytes.fromhex(root[2:])
    assert other != BLOCK_1
    # Deliver the same payload through the new root, with signatures unchecked after the edit.
    payload = consensus.api_json(
        "minimal", GLOAS_FORK, "SignedExecutionPayloadEnvelope", GLOAS_ENVELOPE_1
    )
    as_object(payload, "message")["beacon_block_root"] = root
    envelope = consensus.api_ssz("minimal", GLOAS_FORK, "SignedExecutionPayloadEnvelope", payload)
    steps = _pinned_steps()
    steps.insert(3, ("block", sibling))
    if held:
        steps.insert(4, ("execution_payload", envelope))
    results = consensus.fork_choice(
        "minimal",
        GLOAS_FORK,
        state,
        _pinned_file("anchor_block"),
        [
            *steps,
            ("payload", ("INVALID", latest)),
            ("execution_payload", envelope),
            ("checks", (False, True, None)),
        ],
        verify=False,
        config=GLOAS_CONFIG,
    )
    assert all(result == [None] for result in results[:-2])
    (error,) = results[-2]
    assert isinstance(error, ERROR) and "invalidExecutionPayload" in str(error)
    (read,) = results[-1]
    assert isinstance(read, dict) and consensus.is_store_read(read)
    leaves = read["viable_for_head_roots_and_weights"]
    assert leaves is not None
    # A null hash spares both branches, including any payload already held.
    expected = {(BLOCK_1, EMPTY), (other, EMPTY)}
    if latest is None:
        expected.add((BLOCK_2, EMPTY))
        if held:
            expected.add((other, FULL))
    assert {(leaf["root"], leaf["payload_status"]) for leaf in leaves} == expected


def test_gloas_dropped_block_leaves_a_viable_branch():
    # Block 2 was dropped above the justified anchor, but block 1 without its payload is viable.
    # The head given, block 2 with its payload, is not optimistic; the store does not check it.
    # So the answer depends only on whether a dropped block leaves no viable branch.
    node = consensus.is_optimistic_node(
        "minimal",
        GLOAS_FORK,
        _pinned_file("anchor_state"),
        _pinned_file("anchor_block"),
        _gloas_invalid_steps(_envelope_parent_hash(GLOAS_ENVELOPE_1)),
        [],
        BLOCK_2,
        verify=False,
        config=GLOAS_CONFIG,
        head_payload_status=FULL,
    )
    assert node is False


# The anchor builds on a payload that the store does not hold.
GLOAS_ANCHOR_ROOT = gloas_root(_pinned_file("anchor_block"))


@pytest.mark.parametrize(
    ("roots", "status"),
    [([], EMPTY), ([], PENDING), ([GLOAS_ANCHOR_ROOT], PENDING)],
    ids=["empty", "pending", "pending with its own payload optimistic"],
)
def test_gloas_head_on_a_payload_the_store_lacks(roots: list[bytes], status: int):
    # The head reads the payload that its block builds on, which the store lacks.
    message = (
        f"optimistic sync: the payload of the block 0x{GLOAS_ANCHOR_ROOT.hex()} is not verified"
    )
    with raises(ERROR, message) as info:
        _gloas_optimistic_node(roots, status, GLOAS_ANCHOR_ROOT)
    assert info.value.code == 39


@pytest.mark.parametrize("status", [FULL, EMPTY, PENDING], ids=["full", "empty", "pending"])
def test_gloas_unknown_head_block(status: int):
    # The head reads the bid of its block, so the store must know that block.
    head = bytes([0x11]) * 32
    with raises(ERROR, f"optimistic sync: no known block has root 0x{head.hex()}") as info:
        _gloas_optimistic_node([], status, head)
    assert info.value.code == 2


def test_unknown_head_payload_status():
    with raises(ERROR, "unknown payload status 3") as info:
        _gloas_optimistic_node([], 3)
    assert info.value.code == 0
    with raises(ERROR, "unknown payload status 3") as info:
        consensus.latest_verified_ancestor(
            "minimal", GLOAS_FORK, GLOAS_BLOCKS, [], GC, payload_status=3
        )
    assert info.value.code == 0


def test_optimistic_node_head_of_another_length():
    anchor_state, anchor_block = _case_file("anchor_state"), _case_file("anchor_block")
    with raises(ERROR, "expected 32 bytes, got 31") as info:
        consensus.is_optimistic_node("minimal", FORK, anchor_state, anchor_block, [], [], bytes(31))
    assert info.value.code == 0


@pytest.mark.parametrize("call", _EXPORTS, ids=_IDS)
def test_block_that_does_not_decode(call):
    with raises(ERROR, "input rejected: EthLib.Serialization.Ssz.Err.scopeTooSmall 84 0") as info:
        call(FORK, b"")
    assert info.value.code == 0


def test_roots_of_another_length():
    with raises(ERROR, "expected 32 bytes, got 31") as info:
        consensus.latest_verified_ancestor("mainnet", FORK, BLOCKS, [], bytes(31))
    assert info.value.code == 0
    with raises(ERROR, "expected 32 bytes, got 33") as info:
        consensus.on_valid_payload("mainnet", FORK, BLOCKS, [bytes(33)], RA)
    assert info.value.code == 0


def test_roots_must_be_bytes():
    with raises(TypeError, "cannot pass a value of type bytearray to Lean"):
        # A wrong type on purpose: the test asserts the runtime rejection.
        consensus.on_valid_payload("mainnet", FORK, BLOCKS, [bytearray(RA)], RA)  # ty: ignore[invalid-argument-type]
