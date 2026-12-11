"""The check of a req/resp response against its request, one rule at a time."""

import pytest

from ethlib import consensus
from ethlib.consensus import (
    ResponseBlock,
    ResponseEnvelope,
    ResponseInclusionList,
    ResponseLightClientBootstrap,
    ResponseLightClientUpdate,
    ResponseSidecar,
)
from ethlib.errors import ConsensusError
from raising import raises

# Each request is written here as SSZ bytes, field by field, as in the req/resp tests.
#
# An integer takes 8 bytes, little-endian; a root takes 32 bytes.
#
# A list of fixed-size items is their bytes in order.
#
# A field of variable size is a 4-byte offset in the fixed part, its bytes after.
#
# The values below are those of the mainnet preset and configuration:
#
# - MAX_REQUEST_BLOCKS is 1024, and MAX_REQUEST_BLOCKS_DENEB 128 from Deneb.
# - MAX_REQUEST_PAYLOADS is 128.
# - MAX_BLOBS_PER_BLOCK is 6, and MAX_BLOBS_PER_BLOCK_ELECTRA 9 from Electra.
# - NUMBER_OF_COLUMNS is 128.
# - INCLUSION_LIST_COMMITTEE_SIZE and MAX_REQUEST_INCLUSION_LIST are both 16.
# - MAX_REQUEST_LIGHT_CLIENT_UPDATES is 128, and a sync committee period has 8192 slots.
# - The periods of Altair, Deneb, Electra and Fulu start at 290, 1053, 1422 and 1607.
#
# The light client checks read the fork epochs and the lengths of an epoch and a period.
# The minimal preset and configuration change all three.
# The minimal preset and configuration change none of the values that the other checks read.
# The limits above and the number of columns and seats are the same as on mainnet.
# So only the light client checks run under the name minimal.

PREFIX = "/eth2/beacon_chain/req/"


def _id(name: str, version: int = 1) -> str:
    return f"{PREFIX}{name}/{version}/ssz_snappy"


def _u64(*values: int) -> bytes:
    return b"".join(value.to_bytes(8, "little") for value in values)


def _root(n: int) -> bytes:
    return n.to_bytes(32, "big")


def _offset(n: int) -> bytes:
    return n.to_bytes(4, "little")


def _chain(start_slot: int, length: int) -> list[ResponseBlock]:
    # Blocks at consecutive slots, each naming the one before it as its parent.
    return [(start_slot + i, _root(i), _root(i + 1)) for i in range(length)]


def _envelopes(start_slot: int, length: int) -> list[ResponseEnvelope]:
    # Envelopes at consecutive slots, each payload naming the one before it as its parent.
    return [(start_slot + i, _root(1000 + i), _root(i), _root(i + 1)) for i in range(length)]


def _blob_slots(start_slot: int, slots: int, blobs: int) -> list[ResponseSidecar]:
    # Each slot has one block, with blobs of indices 0 to blobs - 1.
    return [(start_slot + s, _root(s), i) for s in range(slots) for i in range(blobs)]


A, B, C = _root(0xA), _root(0xB), _root(0xC)

# Blocks by range: start slot 10, count 4, so slots 10 to 13, with step 1.

BLOCKS_BY_RANGE = _u64(10, 4, 1)


@pytest.mark.parametrize(
    "items, valid",
    [
        pytest.param([], True, id="empty"),
        pytest.param([(10, A, B), (11, B, C)], True, id="linked"),
        pytest.param([(10, A, B), (13, B, C)], True, id="skipped-slots"),
        pytest.param([(13, A, B)], True, id="last-slot"),
        pytest.param([(9, A, B)], False, id="before-start"),
        pytest.param([(14, A, B)], False, id="after-end"),
        pytest.param([(11, A, B), (10, B, C)], False, id="slots-descend"),
        pytest.param([(11, A, B), (11, B, C)], False, id="slot-repeats"),
        pytest.param([(10, A, B), (11, A, C)], False, id="parent-not-linked"),
    ],
)
def test_blocks_by_range(items: list[ResponseBlock], valid: bool) -> None:
    protocol = _id("beacon_blocks_by_range", 2)
    assert consensus.reqresp_is_valid_response("pectra", protocol, BLOCKS_BY_RANGE, items) is valid


def test_blocks_by_range_step_two_skips_the_parent_link() -> None:
    # A step other than 1 keeps the range of slots, and drops only the parent link.
    request = _u64(10, 4, 2)
    protocol = _id("beacon_blocks_by_range", 2)
    unlinked = [(10, A, B), (11, A, C)]
    assert consensus.reqresp_is_valid_response("pectra", protocol, request, unlinked)
    assert not consensus.reqresp_is_valid_response("pectra", protocol, request, [(14, A, B)])
    descending = [(11, A, B), (10, A, C)]
    assert not consensus.reqresp_is_valid_response("pectra", protocol, request, descending)


@pytest.mark.parametrize(
    "fork, version, limit", [("phase0", 1, 1024), ("dencun", 2, 128), ("hegota", 2, 128)]
)
def test_blocks_by_range_request_limit(fork: str, version: int, limit: int) -> None:
    # The count of 2000 slots allows more blocks than the request limit of the fork.
    # Phase0 has only the first version of the protocol.
    request, protocol = _u64(0, 2000, 1), _id("beacon_blocks_by_range", version)
    assert consensus.reqresp_is_valid_response(fork, protocol, request, _chain(0, limit))
    assert not consensus.reqresp_is_valid_response(fork, protocol, request, _chain(0, limit + 1))


def test_blocks_by_range_ascending_slots_imply_count_bound() -> None:
    # Blocks at ascending slots inside a range of count slots number at most the count.
    # So a response over the count also breaks the order, and the count has no case of its own.
    request, protocol = _u64(10, 2, 1), _id("beacon_blocks_by_range", 2)
    assert consensus.reqresp_is_valid_response("pectra", protocol, request, _chain(10, 2))
    over = [*_chain(10, 2), (11, _root(2), _root(3))]
    assert not consensus.reqresp_is_valid_response("pectra", protocol, request, over)


# Blocks by root: the roots A and B.


@pytest.mark.parametrize(
    "items, valid",
    [
        pytest.param([], True, id="empty"),
        pytest.param([(5, C, A), (9, C, B)], True, id="both"),
        pytest.param([(9, C, B), (5, C, A)], True, id="any-order"),
        pytest.param([(5, A, C)], False, id="not-requested"),
        pytest.param([(5, C, A), (5, C, A)], True, id="repeat-within-length"),
        pytest.param([(5, C, A), (5, C, A), (5, C, A)], False, id="over-length"),
    ],
)
@pytest.mark.parametrize("version", [1, 2])
def test_blocks_by_root(items: list[ResponseBlock], valid: bool, version: int) -> None:
    protocol = _id("beacon_blocks_by_root", version)
    assert consensus.reqresp_is_valid_response("pectra", protocol, A + B, items) is valid


# Blocks by head: the root C and a count of 3.
# A block is its slot, parent root and root, and the response walks back from the block at C.

BLOCKS_BY_HEAD = C + _u64(3)

D = _root(0xD)


def _ancestry(head_slot: int, length: int) -> list[ResponseBlock]:
    # Blocks at descending slots from the head, each the parent of the one before it.
    return [(head_slot - i, _root(i + 1), _root(i)) for i in range(length)]


@pytest.mark.parametrize(
    "items, valid",
    [
        pytest.param([], True, id="empty"),
        pytest.param([(20, B, C)], True, id="head-only"),
        pytest.param([(20, B, C), (18, A, B)], True, id="parent-linked"),
        pytest.param([(20, B, C), (18, A, B), (9, D, A)], True, id="full-count"),
        pytest.param([(20, B, A)], False, id="other-head"),
        pytest.param([(18, A, B)], False, id="starts-below-head"),
        pytest.param([(20, B, C), (18, A, D)], False, id="parent-not-linked"),
        pytest.param([(20, B, C), (21, A, B)], False, id="slots-ascend"),
        pytest.param([(20, B, C), (20, A, B)], False, id="slot-repeats"),
        pytest.param([(20, B, C), (18, A, B), (9, D, A), (5, C, D)], False, id="over-count"),
    ],
)
def test_blocks_by_head(items: list[ResponseBlock], valid: bool) -> None:
    protocol = _id("beacon_blocks_by_head")
    assert consensus.reqresp_is_valid_response("fusaka", protocol, BLOCKS_BY_HEAD, items) is valid


@pytest.mark.parametrize("fork", ["fusaka", "glamsterdam", "hegota"])
def test_blocks_by_head_request_limit(fork: str) -> None:
    # A count of 200 blocks allows more than the request limit of 128.
    request, protocol = _root(0) + _u64(200), _id("beacon_blocks_by_head")
    assert consensus.reqresp_is_valid_response(fork, protocol, request, _ancestry(1000, 128))
    over = _ancestry(1000, 129)
    assert not consensus.reqresp_is_valid_response(fork, protocol, request, over)


def test_blocks_by_head_slots_descend_along_the_list() -> None:
    # The second block may be at any lower slot, and the third must be lower still.
    protocol = _id("beacon_blocks_by_head")
    request = _root(0) + _u64(3)
    gap = [(100, _root(1), _root(0)), (50, _root(2), _root(1)), (49, _root(3), _root(2))]
    assert consensus.reqresp_is_valid_response("fusaka", protocol, request, gap)
    back = [(100, _root(1), _root(0)), (50, _root(2), _root(1)), (60, _root(3), _root(2))]
    assert not consensus.reqresp_is_valid_response("fusaka", protocol, request, back)


# Light client updates by range: start period 1500, count 4, so periods 1500 to 1503.
# Each update is the slot of its attested header and the fork digest of its chunk.
# The digest is that of an epoch, on the chain whose genesis validators root is GENESIS_ROOT.
# Periods 1422 to 1606 are those of Electra, and Fulu starts at period 1607.
# Mainnet raises the blob limit at epoch 412672, the first epoch of period 1612.
# That changes the digest within Fulu.

GENESIS_ROOT = _root(0x6E)

UPDATES_BY_RANGE = _u64(1500, 4)

SLOTS_PER_PERIOD = 8192

EPOCHS_PER_PERIOD = 256


def _digest(period: int, name: str = "mainnet", root: bytes = GENESIS_ROOT) -> bytes:
    # The fork digest of the first epoch of a period.
    return consensus.compute_fork_digest(name, root, period * EPOCHS_PER_PERIOD)


def _update(
    period: int, *, digest_period: int | None = None, slot: int = 0
) -> ResponseLightClientUpdate:
    # An update whose attested header is at a slot of the period, by default with its digest.
    digest = _digest(period if digest_period is None else digest_period)
    return (period * SLOTS_PER_PERIOD + slot, digest)


def _valid(
    fork: str,
    protocol: str,
    request: bytes,
    items: list[ResponseLightClientUpdate] | list[ResponseLightClientBootstrap],
    name: str = "mainnet",
) -> bool:
    # The check on the chain of GENESIS_ROOT.
    return consensus.reqresp_is_valid_response(
        fork, protocol, request, items, name=name, genesis_validators_root=GENESIS_ROOT
    )


@pytest.mark.parametrize(
    "items, valid",
    [
        pytest.param([], True, id="empty"),
        pytest.param([_update(1500)], True, id="first-period"),
        pytest.param([_update(p) for p in range(1500, 1504)], True, id="every-period"),
        pytest.param([_update(1501), _update(1502)], True, id="later-first-period"),
        pytest.param([_update(1501), _update(1503)], False, id="skipped-period"),
        pytest.param([_update(1500), _update(1503)], False, id="gap-after-first"),
        pytest.param([_update(1503, slot=8191)], True, id="last-slot"),
        pytest.param([_update(1500, slot=-1)], False, id="before-start"),
        pytest.param([_update(1504)], False, id="after-end"),
        pytest.param([_update(1501), _update(1500)], False, id="periods-descend"),
        pytest.param([_update(1500), _update(1500, slot=1)], False, id="period-repeats"),
        pytest.param([_update(1500, digest_period=1607)], False, id="later-fork"),
        pytest.param([_update(1500, digest_period=1100)], False, id="earlier-fork"),
    ],
)
def test_light_client_updates_by_range(items: list[ResponseLightClientUpdate], valid: bool) -> None:
    protocol = _id("light_client_updates_by_range")
    assert _valid("pectra", protocol, UPDATES_BY_RANGE, items) is valid


@pytest.mark.parametrize(
    "items, valid",
    [
        pytest.param([_update(1606), _update(1607)], True, id="across-fulu"),
        pytest.param(
            [_update(1606), _update(1607, digest_period=1606)], False, id="electra-after-fulu"
        ),
        pytest.param([_update(1606, digest_period=1607)], False, id="fulu-before-fulu"),
    ],
)
def test_light_client_updates_by_range_digest_of_chunk(
    items: list[ResponseLightClientUpdate], valid: bool
) -> None:
    # The digest of a chunk is that of the epoch of the attested header, not the serving fork.
    request, protocol = _u64(1605, 4), _id("light_client_updates_by_range")
    assert _valid("fusaka", protocol, request, items) is valid


def test_light_client_updates_by_range_blob_schedule() -> None:
    # Periods 1611 and 1612 are both of Fulu, but the blob limit changes between them.
    # So the digest of period 1611 is not that of period 1612, though the fork is the same.
    request, protocol = _u64(1611, 2), _id("light_client_updates_by_range")
    assert _digest(1611) != _digest(1612)
    assert _valid("fusaka", protocol, request, [_update(1611), _update(1612)])
    assert not _valid(
        "fusaka", protocol, request, [_update(1611), _update(1612, digest_period=1611)]
    )


def test_light_client_updates_by_range_other_chain() -> None:
    # A digest of the right epoch on another chain is not the digest of this chain.
    protocol = _id("light_client_updates_by_range")
    other = (1500 * SLOTS_PER_PERIOD, _digest(1500, root=_root(0x6F)))
    assert not _valid("pectra", protocol, UPDATES_BY_RANGE, [other])


def test_light_client_updates_by_range_digest_length() -> None:
    protocol = _id("light_client_updates_by_range")
    short = (1500 * SLOTS_PER_PERIOD, _digest(1500)[:3])
    with raises(ConsensusError, "expected 4 bytes, got 3") as info:
        _valid("pectra", protocol, UPDATES_BY_RANGE, [short])
    assert info.value.code == 0


def test_light_client_updates_by_range_before_altair() -> None:
    # A period before Altair has no light client update, whatever the digest of its chunk.
    request, protocol = _u64(289, 2), _id("light_client_updates_by_range")
    for digest_period in (289, 290):
        assert not _valid("altair", protocol, request, [_update(289, digest_period=digest_period)])
    assert _valid("altair", protocol, request, [_update(290)])


def test_light_client_updates_by_range_request_limit() -> None:
    # A count of 200 periods allows more updates than the request limit of 128.
    # Periods 1100 to 1299 are those of Deneb.
    request, protocol = _u64(1100, 200), _id("light_client_updates_by_range")
    full = [_update(p) for p in range(1100, 1228)]
    assert _valid("pectra", protocol, request, full)
    assert not _valid("pectra", protocol, request, [*full, _update(1228)])


def test_light_client_updates_by_range_consecutive_periods_imply_count_bound() -> None:
    # Updates at consecutive periods inside a range of count periods number at most the count.
    # So a response over the count also breaks the order, and the count has no case of its own.
    request, protocol = _u64(1500, 2), _id("light_client_updates_by_range")
    both = [_update(1500), _update(1501)]
    assert _valid("pectra", protocol, request, both)
    assert not _valid("pectra", protocol, request, [*both, _update(1501, slot=1)])


def test_light_client_updates_by_range_minimal() -> None:
    # The minimal configuration leaves Altair at the far future epoch, so every epoch is Phase 0.
    # So no update is valid there, while the empty response is.
    request, protocol = _u64(0, 4), _id("light_client_updates_by_range")
    assert _valid("altair", protocol, request, [], name="minimal")
    items = [(0, _digest(0, name="minimal"))]
    assert not _valid("altair", protocol, request, items, name="minimal")


def test_light_client_updates_by_range_needs_genesis_root() -> None:
    protocol = _id("light_client_updates_by_range")
    message = "the light client checks need the root of the genesis validators"
    with raises(ConsensusError, message) as info:
        consensus.reqresp_is_valid_response("pectra", protocol, UPDATES_BY_RANGE, [])
    assert info.value.code == 0


# Light client bootstrap: the request is the root C of a block.
# Each bootstrap is the slot and root of its beacon header and the fork digest of its chunk.
# Epoch 74240 opens Altair, so its first slot is 2375680, the first slot of period 290.

ALTAIR_SLOT = 74240 * 32


def _bootstrap(
    period: int, root: bytes = C, *, digest_period: int | None = None, slot: int = 0
) -> ResponseLightClientBootstrap:
    # A bootstrap whose header is at a slot of the period, by default with its digest.
    digest = _digest(period if digest_period is None else digest_period)
    return (period * SLOTS_PER_PERIOD + slot, root, digest)


@pytest.mark.parametrize(
    "items, valid",
    [
        pytest.param([], True, id="empty"),
        pytest.param([_bootstrap(1500)], True, id="requested-root"),
        pytest.param([_bootstrap(1606, slot=8191)], True, id="last-slot-of-electra"),
        pytest.param([_bootstrap(1500, B)], False, id="other-root"),
        pytest.param([_bootstrap(1500), _bootstrap(1500)], False, id="two-bootstraps"),
        pytest.param([_bootstrap(1500, digest_period=1607)], False, id="later-fork"),
        pytest.param([_bootstrap(1500, digest_period=1100)], False, id="earlier-fork"),
        pytest.param([_bootstrap(1607, digest_period=1606)], False, id="electra-after-fulu"),
        pytest.param([_bootstrap(1612, digest_period=1611)], False, id="blob-schedule"),
    ],
)
def test_light_client_bootstrap(items: list[ResponseLightClientBootstrap], valid: bool) -> None:
    protocol = _id("light_client_bootstrap")
    assert _valid("pectra", protocol, C, items) is valid


def test_light_client_bootstrap_digest_of_chunk() -> None:
    # The digest of the chunk is that of the epoch of the header, not the serving fork.
    protocol = _id("light_client_bootstrap")
    assert _valid("fusaka", protocol, C, [_bootstrap(1606)])
    assert _valid("fusaka", protocol, C, [_bootstrap(1607)])
    assert not _valid("fusaka", protocol, C, [_bootstrap(1607, digest_period=1606)])


def test_light_client_bootstrap_other_chain() -> None:
    # A digest of the right epoch on another chain is not the digest of this chain.
    protocol = _id("light_client_bootstrap")
    other = (1500 * SLOTS_PER_PERIOD, C, _digest(1500, root=_root(0x6F)))
    assert not _valid("pectra", protocol, C, [other])


def test_light_client_bootstrap_digest_length() -> None:
    protocol = _id("light_client_bootstrap")
    short = (1500 * SLOTS_PER_PERIOD, C, _digest(1500)[:3])
    with raises(ConsensusError, "expected 4 bytes, got 3") as info:
        _valid("pectra", protocol, C, [short])
    assert info.value.code == 0


def test_light_client_bootstrap_before_altair() -> None:
    # A block before Altair has no bootstrap, whatever the digest of its chunk.
    protocol = _id("light_client_bootstrap")
    for digest_period in (289, 290):
        items = [(ALTAIR_SLOT - 1, C, _digest(digest_period))]
        assert not _valid("altair", protocol, C, items)
    assert _valid("altair", protocol, C, [(ALTAIR_SLOT, C, _digest(290))])


def test_light_client_bootstrap_minimal() -> None:
    # The minimal configuration puts every fork from Altair at the far future epoch.
    # So the epoch of slot 0 is in Phase 0.
    # No bootstrap is valid there, while the empty response is.
    protocol = _id("light_client_bootstrap")
    assert _valid("altair", protocol, C, [], name="minimal")
    items = [(0, C, _digest(0, name="minimal"))]
    assert not _valid("altair", protocol, C, items, name="minimal")


def test_light_client_bootstrap_needs_genesis_root() -> None:
    protocol = _id("light_client_bootstrap")
    message = "the light client checks need the root of the genesis validators"
    with raises(ConsensusError, message) as info:
        consensus.reqresp_is_valid_response("pectra", protocol, C, [])
    assert info.value.code == 0


# Blob sidecars by range: start slot 100, count 3, so slots 100 to 102.

BLOBS_BY_RANGE = _u64(100, 3)

# The count has no case of its own: the other rules imply it.


@pytest.mark.parametrize(
    "items, valid",
    [
        pytest.param([], True, id="empty"),
        pytest.param([(100, A, 0), (100, A, 1), (102, B, 0)], True, id="two-blocks"),
        pytest.param([(100, A, 0), (100, A, 1), (100, A, 2)], True, id="last-blobs-may-lack"),
        pytest.param([(102, A, 0)], True, id="last-slot"),
        pytest.param([(99, A, 0)], False, id="before-start"),
        pytest.param([(103, A, 0)], False, id="after-end"),
        pytest.param([(100, A, 1)], False, id="first-index-not-zero"),
        pytest.param([(100, A, 0), (101, B, 1)], False, id="next-block-not-at-zero"),
        pytest.param([(100, A, 0), (100, A, 2)], False, id="index-skipped"),
        pytest.param([(100, A, 0), (100, A, 1), (100, A, 0)], False, id="index-descends"),
        pytest.param([(100, A, 0), (100, A, 0)], False, id="index-repeats"),
        pytest.param([(100, A, 0), (100, B, 1)], False, id="other-root-same-slot"),
        pytest.param([(101, A, 0), (100, B, 0)], False, id="slots-descend"),
    ],
)
def test_blob_sidecars_by_range(items: list[ResponseSidecar], valid: bool) -> None:
    protocol = _id("blob_sidecars_by_range")
    assert consensus.reqresp_is_valid_response("dencun", protocol, BLOBS_BY_RANGE, items) is valid


@pytest.mark.parametrize("fork, blobs", [("dencun", 6), ("pectra", 9), ("fusaka", 9)])
def test_blob_sidecars_by_range_index_bound(fork: str, blobs: int) -> None:
    # The indices of one block run from 0 to the most blobs of one block, less one.
    protocol = _id("blob_sidecars_by_range")
    full = _blob_slots(100, 1, blobs)
    assert consensus.reqresp_is_valid_response(fork, protocol, BLOBS_BY_RANGE, full)
    over = _blob_slots(100, 1, blobs + 1)
    assert not consensus.reqresp_is_valid_response(fork, protocol, BLOBS_BY_RANGE, over)


@pytest.mark.parametrize("fork, blobs", [("dencun", 6), ("pectra", 9)])
def test_blob_sidecars_by_range_request_limit(fork: str, blobs: int) -> None:
    # The request limit is 128 blocks of the most blobs; a count of 200 allows more.
    request, protocol = _u64(0, 200), _id("blob_sidecars_by_range")
    full = _blob_slots(0, 128, blobs)
    assert consensus.reqresp_is_valid_response(fork, protocol, request, full)
    over = _blob_slots(0, 129, blobs)
    assert not consensus.reqresp_is_valid_response(fork, protocol, request, over)


# Blob sidecars by root: the identifiers (A, 0) and (B, 3), each a root and an index.

BLOBS_BY_ROOT = A + _u64(0) + B + _u64(3)


@pytest.mark.parametrize(
    "items, valid",
    [
        pytest.param([], True, id="empty"),
        pytest.param([(7, B, 3), (5, A, 0)], True, id="both-any-order"),
        pytest.param([(5, A, 0), (5, A, 0)], True, id="repeat-within-length"),
        pytest.param([(5, A, 3)], False, id="index-of-other-root"),
        pytest.param([(5, C, 0)], False, id="root-not-requested"),
        pytest.param([(5, A, 0), (5, A, 0), (7, B, 3)], False, id="over-length"),
    ],
)
def test_blob_sidecars_by_root(items: list[ResponseSidecar], valid: bool) -> None:
    protocol = _id("blob_sidecars_by_root")
    assert consensus.reqresp_is_valid_response("pectra", protocol, BLOBS_BY_ROOT, items) is valid


# Column sidecars by range: start slot 50, count 2, columns 3 and 7.
# The columns follow the two integers as a list, at offset 20.

COLUMNS_BY_RANGE = _u64(50, 2) + _offset(20) + _u64(3, 7)

# The count has no case of its own: the other rules imply it.


@pytest.mark.parametrize(
    "items, valid",
    [
        pytest.param([], True, id="empty"),
        pytest.param([(50, A, 3), (50, A, 7), (51, B, 3), (51, B, 7)], True, id="two-blocks"),
        pytest.param([(51, B, 3), (51, B, 7)], True, id="one-block"),
        pytest.param([(50, A, 3)], False, id="requested-column-missing"),
        pytest.param([(50, A, 3), (50, A, 5), (50, A, 7)], False, id="column-not-requested"),
        pytest.param([(50, A, 3), (50, A, 3), (50, A, 7)], False, id="column-repeats"),
        pytest.param([(50, A, 7), (50, A, 3)], False, id="columns-descend"),
        pytest.param([(50, A, 3), (50, B, 7)], False, id="other-root-same-slot"),
        pytest.param([(49, A, 3), (49, A, 7)], False, id="before-start"),
        pytest.param([(52, A, 3), (52, A, 7)], False, id="after-end"),
        pytest.param([(51, B, 3), (51, B, 7), (50, A, 3), (50, A, 7)], False, id="slots-descend"),
    ],
)
def test_data_column_sidecars_by_range(items: list[ResponseSidecar], valid: bool) -> None:
    protocol = _id("data_column_sidecars_by_range")
    assert consensus.reqresp_is_valid_response("fusaka", protocol, COLUMNS_BY_RANGE, items) is valid


def test_data_column_sidecars_by_range_index_bound() -> None:
    # A request may name column 128, but no sidecar has an index of 128 or more.
    # So the only valid response is empty.
    request = _u64(50, 2) + _offset(20) + _u64(3, 128)
    protocol = _id("data_column_sidecars_by_range")
    assert consensus.reqresp_is_valid_response("fusaka", protocol, request, [])
    served = [(50, A, 3), (50, A, 128)]
    assert not consensus.reqresp_is_valid_response("fusaka", protocol, request, served)


def test_data_column_sidecars_by_range_request_limit() -> None:
    # The request limit is 128 blocks of the 128 columns; a count of 200 allows more.
    columns = list(range(128))
    request = _u64(0, 200) + _offset(20) + _u64(*columns)
    protocol = _id("data_column_sidecars_by_range")
    full = [(s, _root(s), c) for s in range(128) for c in columns]
    assert consensus.reqresp_is_valid_response("fusaka", protocol, request, full)
    over = [(s, _root(s), c) for s in range(129) for c in columns]
    assert not consensus.reqresp_is_valid_response("fusaka", protocol, request, over)


# Column sidecars by root: block A for columns 1 and 2, block B for column 5.
# The list holds two identifiers of variable size, so it starts with their two offsets.
# Each identifier is a root and the offset 36 of its columns, then those columns.

FIRST = A + _offset(36) + _u64(1, 2)
SECOND = B + _offset(36) + _u64(5)
COLUMNS_BY_ROOT = _offset(8) + _offset(8 + len(FIRST)) + FIRST + SECOND


@pytest.mark.parametrize(
    "items, valid",
    [
        pytest.param([], True, id="empty"),
        pytest.param([(9, B, 5), (8, A, 2), (8, A, 1)], True, id="all-any-order"),
        pytest.param([(8, A, 1), (8, A, 1), (8, A, 1)], True, id="repeat-within-length"),
        pytest.param([(8, A, 5)], False, id="column-of-other-block"),
        pytest.param([(8, C, 1)], False, id="root-not-requested"),
        pytest.param([(8, A, 1), (8, A, 2), (9, B, 5), (8, A, 1)], False, id="over-length"),
    ],
)
def test_data_column_sidecars_by_root(items: list[ResponseSidecar], valid: bool) -> None:
    protocol = _id("data_column_sidecars_by_root")
    assert consensus.reqresp_is_valid_response("fusaka", protocol, COLUMNS_BY_ROOT, items) is valid


# Payload envelopes by range: start slot 20, count 5, so slots 20 to 24.
# An envelope is its slot, its block root, the parent hash and the hash of its payload.

ENVELOPES_BY_RANGE = _u64(20, 5)

# The count has no case of its own: the other rules imply it.


@pytest.mark.parametrize(
    "items, valid",
    [
        pytest.param([], True, id="empty"),
        pytest.param([(20, A, B, C), (22, B, C, A)], True, id="linked-with-gap"),
        pytest.param([(24, A, B, C)], True, id="last-slot"),
        pytest.param([(19, A, B, C)], False, id="before-start"),
        pytest.param([(25, A, B, C)], False, id="after-end"),
        pytest.param([(22, A, B, C), (21, B, C, A)], False, id="slots-descend"),
        pytest.param([(21, A, B, C), (21, B, C, A)], False, id="slot-repeats"),
        pytest.param([(20, A, B, C), (22, B, B, A)], False, id="parent-not-linked"),
    ],
)
def test_execution_payload_envelopes_by_range(items: list[ResponseEnvelope], valid: bool) -> None:
    protocol = _id("execution_payload_envelopes_by_range")
    result = consensus.reqresp_is_valid_response("glamsterdam", protocol, ENVELOPES_BY_RANGE, items)
    assert result is valid


def test_execution_payload_envelopes_by_range_request_limit() -> None:
    # The request limit is 128 envelopes; a count of 200 allows more.
    request, protocol = _u64(0, 200), _id("execution_payload_envelopes_by_range")
    full = _envelopes(0, 128)
    assert consensus.reqresp_is_valid_response("glamsterdam", protocol, request, full)
    over = _envelopes(0, 129)
    assert not consensus.reqresp_is_valid_response("glamsterdam", protocol, request, over)


@pytest.mark.parametrize(
    "lowered",
    [
        pytest.param("MAX_REQUEST_PAYLOADS", id="payload-limit-lower"),
        pytest.param("MAX_REQUEST_BLOCKS_DENEB", id="block-limit-lower"),
    ],
)
def test_execution_payload_envelopes_by_range_lower_limit(lowered: str) -> None:
    # The response holds at most the lower of the two limits, here 64, and the other stays 128.
    request, protocol = _u64(0, 200), _id("execution_payload_envelopes_by_range")
    config = {lowered: 64}
    full = _envelopes(0, 64)
    assert consensus.reqresp_is_valid_response(
        "glamsterdam", protocol, request, full, config=config
    )
    over = _envelopes(0, 65)
    assert not consensus.reqresp_is_valid_response(
        "glamsterdam", protocol, request, over, config=config
    )


# Payload envelopes by root: the block roots A and B.


@pytest.mark.parametrize(
    "items, valid",
    [
        pytest.param([], True, id="empty"),
        pytest.param([(3, B, C, C), (2, A, C, C)], True, id="both-any-order"),
        pytest.param([(2, A, C, C), (2, A, C, C)], True, id="repeat-within-length"),
        pytest.param([(2, C, A, B)], False, id="root-not-requested"),
        pytest.param([(2, A, C, C), (2, A, C, C), (3, B, C, C)], False, id="over-length"),
    ],
)
def test_execution_payload_envelopes_by_root(items: list[ResponseEnvelope], valid: bool) -> None:
    protocol = _id("execution_payload_envelopes_by_root")
    assert consensus.reqresp_is_valid_response("glamsterdam", protocol, A + B, items) is valid


# Inclusion lists by indices: slot 96, dependent root C, and a bit for each of the 16 seats.
# Bit i of the bitvector, counted from the low bit of the first byte, is seat i.
# The committee holds validator 1000 + i at seat i.

COMMITTEE = [1000 + seat for seat in range(16)]


def _lists_request(*seats: int) -> bytes:
    bits = sum(1 << seat for seat in seats)
    return _u64(96) + C + bits.to_bytes(2, "little")


@pytest.mark.parametrize(
    "items, valid",
    [
        pytest.param([], True, id="empty"),
        pytest.param([(96, 1000, C), (96, 1002, C)], True, id="both-seats"),
        pytest.param([(96, 1002, C)], True, id="one-seat"),
        pytest.param([(96, 1001, C)], False, id="seat-not-requested"),
        pytest.param([(96, 5, C)], False, id="not-in-committee"),
        pytest.param([(97, 1000, C)], False, id="other-slot"),
        pytest.param([(96, 1000, A)], False, id="other-dependent-root"),
        pytest.param([(96, 1000, C), (96, 1000, C)], True, id="repeat-within-seats"),
        pytest.param([(96, 1000, C), (96, 1000, C), (96, 1002, C)], False, id="over-seats"),
    ],
)
def test_inclusion_lists_by_indices(items: list[ResponseInclusionList], valid: bool) -> None:
    protocol, request = _id("inclusion_lists_by_indices"), _lists_request(0, 2)
    result = consensus.reqresp_is_valid_response("hegota", protocol, request, items, COMMITTEE)
    assert result is valid


def test_inclusion_lists_validator_with_several_seats() -> None:
    # Validator 7 holds seats 0 and 3; the request asks for seat 3 alone.
    committee = [7, 1001, 1002, 7, *COMMITTEE[4:]]
    protocol, request = _id("inclusion_lists_by_indices"), _lists_request(3)
    lists = [(96, 7, C)]
    assert consensus.reqresp_is_valid_response("hegota", protocol, request, lists, committee)
    # One requested seat bounds the response at one list.
    twice = [(96, 7, C), (96, 7, C)]
    assert not consensus.reqresp_is_valid_response("hegota", protocol, request, twice, committee)


def test_inclusion_lists_seats_imply_request_limit() -> None:
    # The 16 seats of the committee meet the request limit of 16 lists.
    # So a response over the limit also exceeds the seats asked, and the limit has no case alone.
    protocol, request = _id("inclusion_lists_by_indices"), _lists_request(*range(16))
    lists = [(96, validator, C) for validator in COMMITTEE]
    assert consensus.reqresp_is_valid_response("hegota", protocol, request, lists, COMMITTEE)
    over = [*lists, (96, 1000, C)]
    assert not consensus.reqresp_is_valid_response("hegota", protocol, request, over, COMMITTEE)


@pytest.mark.parametrize("size", [0, 15, 17])
def test_inclusion_lists_committee_size(size: int) -> None:
    protocol, request = _id("inclusion_lists_by_indices"), _lists_request(0)
    committee = list(range(size))
    with raises(ConsensusError, f"the committee has {size} seats, not 16") as info:
        consensus.reqresp_is_valid_response("hegota", protocol, request, [], committee)
    assert info.value.code == 0


def test_committee_read_only_for_inclusion_lists() -> None:
    # Any other protocol ignores the committee, whatever its size.
    protocol = _id("beacon_blocks_by_range", 2)
    assert consensus.reqresp_is_valid_response("pectra", protocol, BLOCKS_BY_RANGE, [], [1, 2])


@pytest.mark.parametrize(
    "fork, protocol",
    [
        ("pectra", _id("status")),
        ("fusaka", _id("status", 2)),
        ("pectra", _id("ping")),
        ("pectra", _id("metadata", 2)),
        ("pectra", _id("goodbye")),
        ("pectra", _id("light_client_optimistic_update")),
        ("pectra", _id("light_client_finality_update")),
    ],
)
def test_protocol_without_check(fork: str, protocol: str) -> None:
    with raises(ConsensusError, f"{protocol} has no response check") as info:
        consensus.reqresp_is_valid_response(fork, protocol, b"", [])
    assert info.value.code == 0


def test_unknown_protocol() -> None:
    protocol = _id("blocks_by_nothing")
    with raises(ConsensusError, f"{protocol} names no protocol") as info:
        consensus.reqresp_is_valid_response("pectra", protocol, b"", [])
    assert info.value.code == 0


def test_protocol_not_at_fork() -> None:
    protocol = _id("blob_sidecars_by_range")
    with raises(ConsensusError, f"{protocol} is not a protocol of shapella") as info:
        consensus.reqresp_is_valid_response("shapella", protocol, _u64(0, 1), [])
    assert info.value.code == 301


def test_unknown_fork() -> None:
    with raises(ConsensusError, "no fork named nofork") as info:
        consensus.reqresp_is_valid_response("nofork", _id("beacon_blocks_by_range"), b"", [])
    assert info.value.code == 0


def test_malformed_request() -> None:
    # The request has three integers, so 24 bytes; 23 are too few.
    protocol = _id("beacon_blocks_by_range", 2)
    with raises(
        ConsensusError, "request rejected: EthLib.Serialization.Ssz.Err.scope 24 23"
    ) as info:
        consensus.reqresp_is_valid_response("pectra", protocol, bytes(23), [])
    assert info.value.code == 3


def test_request_over_its_limit() -> None:
    # From Deneb, a request names at most 128 roots.
    protocol = _id("beacon_blocks_by_root")
    with raises(
        ConsensusError, "request rejected: EthLib.Serialization.Ssz.Err.overLimit 128 129"
    ) as info:
        consensus.reqresp_is_valid_response("pectra", protocol, bytes(32 * 129), [])
    assert info.value.code == 2


def test_malformed_item() -> None:
    # A root of 31 bytes, a sidecar where a block is due, and a tuple of the wrong length.
    protocol = _id("beacon_blocks_by_range", 2)
    with raises(ConsensusError, "expected 32 bytes, got 31") as info:
        consensus.reqresp_is_valid_response("pectra", protocol, BLOCKS_BY_RANGE, [(10, A, A[1:])])
    assert info.value.code == 0
    with raises(ConsensusError, "expected bytes") as info:
        consensus.reqresp_is_valid_response("pectra", protocol, BLOCKS_BY_RANGE, [(10, A, 0)])
    assert info.value.code == 0
    with raises(ConsensusError, "a tuple has more items than expected") as info:
        consensus.reqresp_is_valid_response("pectra", protocol, BLOCKS_BY_RANGE, [(10, A, B, C)])
    assert info.value.code == 0
    with raises(ConsensusError, "a tuple has fewer items than expected") as info:
        consensus.reqresp_is_valid_response("pectra", protocol, BLOCKS_BY_RANGE, [(10, A)])
    assert info.value.code == 0
