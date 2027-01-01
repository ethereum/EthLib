"""The request and response messages of the consensus layer, against their layouts restated here."""

import hashlib

import pytest

from ethlib import consensus
from ethlib.errors import ConsensusError, SszError
from ethlib.networking import reqresp
from ethlib.networking.reqresp import ErrorCodeStop, ResponseChunk
from raising import raises

PREFIX = "/eth2/beacon_chain/req/"


def _id(name: str, version: int | str) -> str:
    return f"{PREFIX}{name}/{version}/ssz_snappy"


PHASE0 = [
    _id("status", 1),
    _id("goodbye", 1),
    _id("beacon_blocks_by_range", 1),
    _id("beacon_blocks_by_root", 1),
    _id("ping", 1),
    _id("metadata", 1),
]
LIGHT_CLIENT = [
    _id("light_client_bootstrap", 1),
    _id("light_client_updates_by_range", 1),
    _id("light_client_finality_update", 1),
    _id("light_client_optimistic_update", 1),
]
ALTAIR = [
    _id("status", 1),
    _id("goodbye", 1),
    _id("beacon_blocks_by_range", 1),
    _id("beacon_blocks_by_range", 2),
    _id("beacon_blocks_by_root", 1),
    _id("beacon_blocks_by_root", 2),
    _id("ping", 1),
    _id("metadata", 1),
    _id("metadata", 2),
] + LIGHT_CLIENT
DENEB = ALTAIR + [_id("blob_sidecars_by_range", 1), _id("blob_sidecars_by_root", 1)]
FULU = (
    [
        _id("status", 1),
        _id("status", 2),
        _id("goodbye", 1),
        _id("beacon_blocks_by_range", 1),
        _id("beacon_blocks_by_range", 2),
        _id("beacon_blocks_by_root", 1),
        _id("beacon_blocks_by_root", 2),
        _id("ping", 1),
        _id("metadata", 1),
        _id("metadata", 2),
        _id("metadata", 3),
    ]
    + LIGHT_CLIENT
    + [
        _id("blob_sidecars_by_range", 1),
        _id("blob_sidecars_by_root", 1),
        _id("data_column_sidecars_by_range", 1),
        _id("data_column_sidecars_by_root", 1),
        _id("beacon_blocks_by_head", 1),
    ]
)
GLOAS = FULU + [
    _id("execution_payload_envelopes_by_range", 1),
    _id("execution_payload_envelopes_by_root", 1),
]


@pytest.mark.parametrize(
    "fork, expected",
    [
        ("phase0", PHASE0),
        ("altair", ALTAIR),
        ("shapella", ALTAIR),
        ("dencun", DENEB),
        ("pectra", DENEB),
        ("fusaka", FULU),
        ("bpo2", FULU),
        ("glamsterdam", GLOAS),
        # Heze adds no protocol and no version.
        ("heze", GLOAS),
    ],
)
def test_protocol_ids(fork: str, expected: list[str]) -> None:
    assert consensus.reqresp_protocol_ids(fork) == expected


def test_parse_protocol_ids() -> None:
    for text in GLOAS:
        name, version = consensus.reqresp_parse_protocol_id(text)
        assert _id(name, version) == text
    assert consensus.reqresp_parse_protocol_id(_id("status", 1)) == ("status", 1)


@pytest.mark.parametrize(
    "text",
    [
        _id("status", 0),
        _id("status", "01"),
        _id("statu", 1),
        f"{PREFIX}status/1/ssz",
        "/eth2/beacon_chain/req/status/1/",
        _id("status", "1a"),
    ],
)
def test_parse_rejects(text: str) -> None:
    with raises(ConsensusError, f"{text} names no protocol"):
        consensus.reqresp_parse_protocol_id(text)


def _chunk(data: bytes) -> bytes:
    return data + bytes(32 - len(data))


def _merkleize(chunks: list[bytes]) -> bytes:
    count = 1
    while count < len(chunks):
        count *= 2
    nodes = chunks + [bytes(32)] * (count - len(chunks))
    while len(nodes) > 1:
        nodes = [hashlib.sha256(nodes[i] + nodes[i + 1]).digest() for i in range(0, len(nodes), 2)]
    return nodes[0]


def _status(
    fork_digest: bytes, finalized: bytes, epoch: int, head: bytes, slot: int
) -> list[bytes]:
    return [
        _chunk(fork_digest),
        finalized,
        _chunk(epoch.to_bytes(8, "little")),
        head,
        _chunk(slot.to_bytes(8, "little")),
    ]


def test_status_v1() -> None:
    digest, finalized, head = bytes.fromhex("6a95a1a9"), bytes(range(32)), bytes(range(32, 64))
    data = digest + finalized + (7).to_bytes(8, "little") + head + (300).to_bytes(8, "little")
    root, again = consensus.reqresp_message("mainnet", "pectra", "Status", data)
    assert again == data
    assert root == _merkleize(_status(digest, finalized, 7, head, 300))


def test_status_v2() -> None:
    digest, finalized, head = bytes(4), bytes(32), bytes([1]) * 32
    fields = digest + finalized + (1).to_bytes(8, "little") + head + (64).to_bytes(8, "little")
    data = fields + (32).to_bytes(8, "little")
    root, again = consensus.reqresp_message("mainnet", "fusaka", "Status", data)
    assert again == data
    chunks = _status(digest, finalized, 1, head, 64) + [_chunk((32).to_bytes(8, "little"))]
    assert root == _merkleize(chunks)
    with raises(SszError, "input rejected: EthLib.Serialization.Ssz.Err.scope 92 84"):
        consensus.reqresp_message("mainnet", "fusaka", "Status", fields)


SEQ_AND_ATTNETS = bytes(range(16))


@pytest.mark.parametrize(
    "fork, data",
    [
        ("phase0", SEQ_AND_ATTNETS),
        ("altair", SEQ_AND_ATTNETS + bytes([0x0F])),
        ("fusaka", SEQ_AND_ATTNETS + bytes([0x05]) + (4).to_bytes(8, "little")),
    ],
)
def test_metadata(fork: str, data: bytes) -> None:
    _, again = consensus.reqresp_message("mainnet", fork, "MetaData", data)
    assert again == data


def test_metadata_syncnets_padding() -> None:
    # Four sync committee subnets leave the top four bits of their byte at zero.
    with raises(SszError, "input rejected: EthLib.Serialization.Ssz.Err.paddingBits 16"):
        consensus.reqresp_message("mainnet", "altair", "MetaData", SEQ_AND_ATTNETS + bytes([0x10]))


def test_ping_and_goodbye() -> None:
    for name in ("Ping", "Goodbye"):
        data = (3).to_bytes(8, "little")
        root, again = consensus.reqresp_message("mainnet", "phase0", name, data)
        assert again == data
        assert root == _chunk(data)


def test_range_request() -> None:
    data = (10).to_bytes(8, "little") + (64).to_bytes(8, "little") + (1).to_bytes(8, "little")
    _, again = consensus.reqresp_message("mainnet", "phase0", "BeaconBlocksByRangeRequest", data)
    assert again == data


@pytest.mark.parametrize("fork, limit", [("pectra", 128), ("shapella", 1024)])
def test_root_request_limit(fork: str, limit: int) -> None:
    data = bytes(32 * limit)
    _, again = consensus.reqresp_message("mainnet", fork, "BeaconBlocksByRootRequest", data)
    assert again == data
    with raises(
        SszError, f"input rejected: EthLib.Serialization.Ssz.Err.overLimit {limit} {limit + 1}"
    ):
        consensus.reqresp_message("mainnet", fork, "BeaconBlocksByRootRequest", data + bytes(32))


def _range(*values: int) -> bytes:
    return b"".join(value.to_bytes(8, "little") for value in values)


@pytest.mark.parametrize(
    "fork, name, data",
    [
        ("altair", "LightClientUpdatesByRangeRequest", _range(400, 8)),
        ("dencun", "BlobSidecarsByRangeRequest", _range(10, 64)),
        ("fusaka", "BeaconBlocksByHeadRequest", bytes(range(32)) + _range(64)),
        ("glamsterdam", "ExecutionPayloadEnvelopesByRangeRequest", _range(400, 8)),
    ],
)
def test_two_field_requests(fork: str, name: str, data: bytes) -> None:
    # Two fields of fixed size: the root of their two chunks.
    root, again = consensus.reqresp_message("mainnet", fork, name, data)
    assert again == data
    first, second = data[:-8], data[-8:]
    assert root == hashlib.sha256(_chunk(first) + _chunk(second)).digest()


@pytest.mark.parametrize(
    "name, fork",
    [
        ("LightClientUpdatesByRangeRequest", "phase0"),
        ("BlobSidecarsByRangeRequest", "shapella"),
        ("BlobSidecarsByRootRequest", "shapella"),
        ("DataColumnSidecarsByRangeRequest", "pectra"),
        ("DataColumnSidecarsByRootRequest", "pectra"),
        ("BeaconBlocksByHeadRequest", "pectra"),
        ("ExecutionPayloadEnvelopesByRangeRequest", "fusaka"),
        ("ExecutionPayloadEnvelopesByRootRequest", "fusaka"),
    ],
)
def test_request_before_its_fork(name: str, fork: str) -> None:
    with raises(SszError, f"no message {name} at {fork}"):
        consensus.reqresp_message("mainnet", fork, name, bytes(16))


# A blob identifier is a root and an index: 40 bytes.
@pytest.mark.parametrize("fork, limit", [("dencun", 128 * 6), ("pectra", 128 * 9)])
def test_blob_root_request_limit(fork: str, limit: int) -> None:
    data = bytes(40 * limit)
    _, again = consensus.reqresp_message("mainnet", fork, "BlobSidecarsByRootRequest", data)
    assert again == data
    with raises(
        SszError, f"input rejected: EthLib.Serialization.Ssz.Err.overLimit {limit} {limit + 1}"
    ):
        consensus.reqresp_message("mainnet", fork, "BlobSidecarsByRootRequest", data + bytes(40))


def test_column_range_request() -> None:
    # Two fixed fields, then the offset of the list of columns.
    columns = _range(0, 5, 127)
    data = _range(10, 4) + (20).to_bytes(4, "little") + columns
    name = "DataColumnSidecarsByRangeRequest"
    _, again = consensus.reqresp_message("mainnet", "fusaka", name, data)
    assert again == data
    # The list holds at most the 128 columns.
    many = _range(10, 4) + (20).to_bytes(4, "little") + bytes(8 * 129)
    with raises(SszError, "input rejected: EthLib.Serialization.Ssz.Err.overLimit 128 129"):
        consensus.reqresp_message("mainnet", "fusaka", name, many)


def test_column_root_request() -> None:
    # One identifier: the offset of the identifier, its root, the offset of its columns.
    identifier = bytes([7]) * 32 + (36).to_bytes(4, "little") + _range(3, 64)
    data = (4).to_bytes(4, "little") + identifier
    name = "DataColumnSidecarsByRootRequest"
    _, again = consensus.reqresp_message("minimal", "fusaka", name, data)
    assert again == data
    # The request names at most 128 blocks.
    assert consensus.reqresp_message(
        "minimal", "fusaka", "DataColumnSidecarsByRootRequest", _identifiers(128)
    )[1] == _identifiers(128)
    with raises(SszError, "input rejected: EthLib.Serialization.Ssz.Err.overLimit 128 129"):
        consensus.reqresp_message(
            "minimal", "fusaka", "DataColumnSidecarsByRootRequest", _identifiers(129)
        )


def _identifiers(count: int) -> bytes:
    # Identifiers with no column: their offsets, then each a root and the offset of its columns.
    offsets = b"".join((4 * count + 36 * i).to_bytes(4, "little") for i in range(count))
    return offsets + (bytes(32) + (36).to_bytes(4, "little")) * count


def test_envelope_root_request_limit() -> None:
    # The request names at most 128 block roots.
    data = bytes(32 * 128)
    name = "ExecutionPayloadEnvelopesByRootRequest"
    _, again = consensus.reqresp_message("mainnet", "glamsterdam", name, data)
    assert again == data
    with raises(SszError, "input rejected: EthLib.Serialization.Ssz.Err.overLimit 128 129"):
        consensus.reqresp_message("mainnet", "glamsterdam", name, data + bytes(32))


def test_error_message_limit() -> None:
    consensus.reqresp_message("mainnet", "phase0", "ErrorMessage", bytes(256))
    with raises(SszError, "input rejected: EthLib.Serialization.Ssz.Err.overLimit 256 257"):
        consensus.reqresp_message("mainnet", "phase0", "ErrorMessage", bytes(257))


# Before Gloas: 256 + CHURN_LIMIT_QUOTIENT // 2, with 65536 on mainnet and 32 on minimal.
# From Gloas, EIP-8061: 256 + (3 * E * C // (2 * C + 3 * E)) // 2.
# Mainnet has E = 32768 and C = 65536, minimal has E = 16 and C = 32.
@pytest.mark.parametrize(
    ("name", "before", "after"), [("mainnet", 33024, 14299), ("minimal", 272, 262)]
)
@pytest.mark.parametrize("fork", ["london", "phase0", "fusaka", "bpo5", "glamsterdam"])
def test_min_epochs_for_block_requests(name: str, before: int, after: int, fork: str) -> None:
    expected = after if fork == "glamsterdam" else before
    assert consensus.compute_min_epochs_for_block_requests(fork, name) == expected


def test_min_epochs_for_block_requests_unknown_fork() -> None:
    with raises(ConsensusError, "no fork named nofork"):
        consensus.compute_min_epochs_for_block_requests("nofork")


# A requester must not make more than MAX_CONCURRENT_REQUESTS concurrent requests per protocol ID.
# The constant is 2 in the phase 0 networking specification.

STATUS = _id("status", 1)
STATUS_V2 = _id("status", 2)


@pytest.mark.parametrize(
    ("open_streams", "allowed"),
    [
        pytest.param([], True, id="none open"),
        pytest.param([STATUS], True, id="one open"),
        pytest.param([STATUS, STATUS], False, id="two open"),
        pytest.param([STATUS, STATUS, STATUS], False, id="three open"),
        pytest.param([STATUS_V2, STATUS_V2, _id("ping", 1)], True, id="other ids"),
        pytest.param((STATUS_V2, STATUS), True, id="tuple"),
    ],
)
def test_may_open_stream(open_streams: list[str] | tuple[str, ...], allowed: bool):
    assert consensus.reqresp_may_open_stream(open_streams, STATUS) is allowed


def test_may_open_stream_unknown_id():
    with raises(ConsensusError, "/eth2/beacon_chain/req/x/1/ssz_snappy names no protocol"):
        consensus.reqresp_may_open_stream([_id("x", 1)], STATUS)


# A response stream is read chunk by chunk, each at the bounds of the fork that its digest names.
# The epochs at which Altair and Bellatrix start on mainnet are 74240 and 144896.

ROOT = bytes(range(32))
BLOCKS_BY_RANGE = _id("beacon_blocks_by_range", 2)


def _block_chunk(fork: str, epoch: int) -> tuple[bytes, ResponseChunk]:
    # The smallest block of the fork, under the digest of an epoch of that fork.
    digest = consensus.compute_fork_digest("mainnet", ROOT, epoch)
    low, _ = consensus.reqresp_response_bounds(fork, BLOCKS_BY_RANGE)
    chunk = ResponseChunk(0, digest, bytes(low))
    return reqresp.encode_response_chunk(chunk), chunk


def test_read_stream_across_a_fork():
    # An Altair block then a Bellatrix block: each chunk has the bounds of its own fork.
    altair, altair_chunk = _block_chunk("altair", 74240)
    bellatrix, bellatrix_chunk = _block_chunk("bellatrix", 144896)
    read = consensus.reqresp_read_stream("fusaka", BLOCKS_BY_RANGE, ROOT, 4, altair + bellatrix)
    assert read == (
        [("altair", altair_chunk), ("bellatrix", bellatrix_chunk)],
        "end_of_stream",
    )
    # Each chunk is the one that the decoder of one chunk gives for its bytes.
    for data, (fork, chunk) in zip((altair, bellatrix), read.chunks, strict=True):
        assert consensus.reqresp_decode_chunk("fusaka", BLOCKS_BY_RANGE, ROOT, data) == (
            fork,
            chunk,
        )


def test_read_stream_checks_each_chunk_at_its_fork():
    # A Phase 0 block under the digest of Altair is below the bounds of Altair.
    altair, altair_chunk = _block_chunk("altair", 74240)
    phase0_low, _ = consensus.reqresp_response_bounds("phase0", _id("beacon_blocks_by_range", 1))
    altair_low, _ = consensus.reqresp_response_bounds("altair", BLOCKS_BY_RANGE)
    digest = consensus.compute_fork_digest("mainnet", ROOT, 74240)
    short = reqresp.encode_response_chunk(ResponseChunk(0, digest, bytes(phase0_low)))
    read = consensus.reqresp_read_stream("fusaka", BLOCKS_BY_RANGE, ROOT, 4, altair + short)
    # The chunk before the invalid one is kept.
    assert read.chunks == [("altair", altair_chunk)]
    assert isinstance(read.stop, ConsensusError)
    assert (read.stop.code, read.stop.message) == (
        9,
        f"declared length {phase0_low} is below {altair_low}",
    )


def test_read_stream_unknown_digest():
    # A digest that no epoch of the chain has names no fork, so the chunk has no bounds.
    altair, altair_chunk = _block_chunk("altair", 74240)
    unknown = reqresp.encode_response_chunk(ResponseChunk(0, bytes(4), bytes(8)))
    read = consensus.reqresp_read_stream("fusaka", BLOCKS_BY_RANGE, ROOT, 4, altair + unknown)
    assert read.chunks == [("altair", altair_chunk)]
    assert isinstance(read.stop, ConsensusError)
    assert (read.stop.code, read.stop.message) == (
        305,
        "no epoch of the chain has the digest 0x00000000",
    )


def test_read_stream_error_code():
    # An error chunk stops the reader, with its code and message and no context bytes.
    altair, altair_chunk = _block_chunk("altair", 74240)
    error = reqresp.encode_response_chunk(ResponseChunk(3, b"", b"gone"))
    read = consensus.reqresp_read_stream("fusaka", BLOCKS_BY_RANGE, ROOT, 4, altair + error)
    assert read == ([("altair", altair_chunk)], ErrorCodeStop(3, b"gone"))


def test_read_stream_error_code_with_an_invalid_message():
    # An error message of 300 bytes is above the 256 of the specification, so it fails validation.
    altair, altair_chunk = _block_chunk("altair", 74240)
    # Code 3, then the varint of 300: 0xac 0x02.
    error = bytes([3, 0xAC, 0x02])
    read = consensus.reqresp_read_stream("fusaka", BLOCKS_BY_RANGE, ROOT, 4, altair + error)
    assert read.chunks == [("altair", altair_chunk)]
    assert isinstance(read.stop, ErrorCodeStop)
    assert read.stop.code == 3
    # The reason keeps the code, with a ConsensusError of code 2, a length out of bounds.
    assert isinstance(read.stop.message, ConsensusError)
    assert read.stop.message.code == 2


def test_read_stream_requested_count():
    altair, altair_chunk = _block_chunk("altair", 74240)
    read = consensus.reqresp_read_stream("fusaka", BLOCKS_BY_RANGE, ROOT, 1, altair + altair)
    assert read == ([("altair", altair_chunk)], "requested_count")


def test_read_stream_without_digest():
    # Ping sends no context bytes, so its chunks have the fork of the exchange.
    chunk = ResponseChunk(0, b"", bytes(8))
    data = reqresp.encode_response_chunk(chunk)
    read = consensus.reqresp_read_stream("phase0", _id("ping", 1), ROOT, 1, data)
    assert read == ([("phase0", chunk)], "end_of_stream")


def test_read_stream_protocol_not_at_fork():
    protocol = _id("blob_sidecars_by_range", 1)
    with raises(ConsensusError, f"{protocol} is not a protocol of altair") as info:
        consensus.reqresp_read_stream("altair", protocol, ROOT, 1, b"")
    assert info.value.code == 301


def test_read_stream_digest_before_the_first_fork_of_the_protocol():
    # Blob sidecars by range starts at Deneb, so a Phase 0 digest names a fork without it.
    protocol = _id("blob_sidecars_by_range", 1)
    digest = consensus.compute_fork_digest("mainnet", ROOT, 0)
    data = reqresp.encode_response_chunk(ResponseChunk(0, digest, bytes(8)))
    read = consensus.reqresp_read_stream("fusaka", protocol, ROOT, 1, data)
    assert read.chunks == []
    assert isinstance(read.stop, ConsensusError)
    assert (read.stop.code, read.stop.message) == (301, f"{protocol} is not a protocol of phase0")


def test_read_stream_blob_parameter_digest_is_read_at_fulu():
    # On mainnet the first blob-parameter epoch, 412672, follows Fulu at 411392 with its own digest.
    fulu_digest = consensus.compute_fork_digest("mainnet", ROOT, 411392)
    data, chunk = _block_chunk("fusaka", 412672)
    assert chunk.context != fulu_digest
    read = consensus.reqresp_read_stream("fusaka", BLOCKS_BY_RANGE, ROOT, 1, data)
    assert read == ([("fusaka", chunk)], "end_of_stream")


# A responder reads a request at the fork of the exchange: the protocol, the payload, then its type.
# Any failure is answered with the error chunk of code 1, InvalidRequest, and an empty message.

INVALID_REQUEST = ResponseChunk(1, b"", b"")
BLOCKS_BY_ROOT = _id("beacon_blocks_by_root", 2)


def test_handle_request_by_root():
    # A request by root is a list of 32-byte roots.
    data = reqresp.encode_payload(ROOT)
    assert consensus.reqresp_handle_request("fusaka", BLOCKS_BY_ROOT, data) == (ROOT, None)


def test_handle_request_that_does_not_deserialize():
    # 33 bytes are within the length bounds of a list of roots, but are no whole number of roots.
    data = reqresp.encode_payload(bytes(33))
    request, response = consensus.reqresp_handle_request("fusaka", BLOCKS_BY_ROOT, data)
    assert isinstance(request, ConsensusError)
    assert request.code == 401
    assert response == INVALID_REQUEST


def test_handle_request_unknown_status_version():
    # Status has versions 1 and 2 only, so version 3 is no protocol of the fork.
    protocol = _id("status", 3)
    data = reqresp.encode_payload(bytes(92))
    request, response = consensus.reqresp_handle_request("fusaka", protocol, data)
    assert isinstance(request, ConsensusError)
    assert (request.code, request.message) == (301, f"{protocol} is not a protocol of fusaka")
    assert response == INVALID_REQUEST


def test_handle_request_without_content():
    # Metadata carries no request, so the request has no byte, and any byte makes it invalid.
    protocol = _id("metadata", 2)
    assert consensus.reqresp_handle_request("altair", protocol, b"") == (b"", None)
    request, response = consensus.reqresp_handle_request("altair", protocol, b"\x00")
    assert isinstance(request, ConsensusError)
    assert request.code == 11
    assert response == INVALID_REQUEST


def test_handle_request_length_out_of_bounds():
    # A ping carries 8 bytes, so a payload of 9 bytes is out of its bounds.
    data = reqresp.encode_payload(bytes(9))
    request, response = consensus.reqresp_handle_request("phase0", _id("ping", 1), data)
    assert isinstance(request, ConsensusError)
    assert request.code == 2
    assert response == INVALID_REQUEST
