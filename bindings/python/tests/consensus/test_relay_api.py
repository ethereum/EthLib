"""The Relay API: submissions against the relay specification, and the list of validators."""

import hashlib
import json
import re
import struct
from collections.abc import Callable, Iterator
from functools import cache, partial
from itertools import count
from pathlib import Path
from typing import Any, NamedTuple

import pytest

from ethlib import consensus
from ethlib.errors import SszError
from ethlib.networking import snappy
from raising import raises

# The examples and the fork documents of the relay specification, pinned in tests/sources.toml.
RELAY = Path(__file__).resolve().parents[4] / "tests/consensus/relay_api"
# The forks of the relay specification, by their consensus version names, in order.
VERSIONS = ["bellatrix", "capella", "deneb", "electra", "fulu"]
# The key that the examples leave out of their bid traces, and a value that fills it.
MISSING = "proposer_pubkey"
PROPOSER = "0x" + "ab" * 48
# The SSZ widths of a bid trace, of an offset and of a signature.
BID_TRACE_SIZE = 236
OFFSET_SIZE = 4
SIGNATURE_SIZE = 96
ZERO = bytes(32)
# The bytes of a blob, and the forks whose example holds a blob of 32 bytes instead.
BLOB_SIZE = 131_072
SHORT_BLOBS = ["deneb", "electra"]


def _sha(data: bytes) -> bytes:
    """The SHA-256 digest of the bytes."""
    return hashlib.sha256(data).digest()


@cache
def _zero_root(depth: int) -> bytes:
    """The root of a tree of zero chunks of a depth."""
    return ZERO if depth == 0 else _sha(_zero_root(depth - 1) * 2)


def _merkleize(chunks: list[bytes], limit: int) -> bytes:
    """The root of chunks in a tree with room for `limit` of them, padded with zero chunks."""
    assert len(chunks) <= limit
    depth = max(limit - 1, 0).bit_length()
    layer = chunks or [ZERO]
    for level in range(depth):
        if len(layer) % 2:
            layer = [*layer, _zero_root(level)]
        layer = [_sha(layer[i] + layer[i + 1]) for i in range(0, len(layer), 2)]
    return layer[0]


def _mix_in_length(root: bytes, length: int) -> bytes:
    """A root with the length of its list mixed in."""
    return _sha(root + length.to_bytes(32, "little"))


def _pack(data: bytes) -> list[bytes]:
    """Bytes cut into chunks of 32, the last one padded with zeros."""
    return [data[i : i + 32].ljust(32, b"\0") for i in range(0, len(data), 32)]


class Relay(NamedTuple):
    """The custom types, constants and containers of the relay documents up to a fork."""

    types: dict[str, str]
    constants: dict[str, int]
    containers: dict[str, list[tuple[str, str]]]


TABLE_ROW = re.compile(r"^\|\s*`(\w+)`\s*\|\s*`([^`]+)`")
CLASS = re.compile(r"```python\nclass (\w+)\(Container\):\n(.*?)```", re.S)
FIELD = re.compile(r"^\s+(\w+): (.+?)\s*$", re.M)
UINT_CONSTANT = re.compile(r"(?:uint64\()?(?:2\*\*(\d+)|(\d+))\)?")


def _constant(text: str) -> int:
    """The value of a constant as the tables write it: `uint64(2**8)`, `2**5` or `uint64(1)`."""
    match = UINT_CONSTANT.fullmatch(text)
    assert match, text
    power, plain = match.groups()
    return 1 << int(power) if power else int(plain)


@cache
def _relay(version: str) -> Relay:
    """The definitions of the relay specification at a fork, with those of earlier forks."""
    before = _relay(VERSIONS[VERSIONS.index(version) - 1]) if version != VERSIONS[0] else None
    types = dict(before.types) if before else {}
    constants = dict(before.constants) if before else {}
    containers = dict(before.containers) if before else {}
    text = (RELAY / "specs" / version / "builder.md").read_text()
    for section in re.split(r"^## ", text, flags=re.M):
        rows = [TABLE_ROW.match(line) for line in section.splitlines()]
        found = [(row[1], row[2]) for row in rows if row]
        if section.startswith("Custom types"):
            types.update(found)
        elif section.startswith("Constants"):
            constants.update((name, _constant(value)) for name, value in found)
    # A later block of the same name replaces the earlier one, as a modified container does.
    for name, body in CLASS.findall(text):
        lines = [line for line in body.splitlines() if line.strip()]
        fields = [FIELD.fullmatch(line) for line in lines if not line.strip().startswith("#")]
        # Every line of a body is a field or a comment, so no field is dropped unseen.
        assert fields and all(fields), name
        containers[name] = [(field[1], field[2]) for field in fields if field]
    return Relay(types, constants, containers)


def _limit(relay: Relay, text: str) -> int:
    """The value of a bound: a product of constants and numbers."""
    value = 1
    for factor in text.split("*"):
        factor = factor.strip()
        value *= int(factor) if factor.isdigit() else relay.constants[factor]
    return value


def _hex(value: str) -> bytes:
    """The bytes of a 0x-prefixed hex string."""
    assert value.startswith("0x")
    return bytes.fromhex(value[2:])


BYTES = re.compile(r"Bytes(\d+)")
GENERIC = re.compile(r"(\w+)\[(.+)\]")
# The widths of the integer types of the relay documents, in bytes.
UINTS = {"uint64": 8, "uint256": 32}


def _list_bound(relay: Relay, arguments: str) -> tuple[str, int]:
    """The element type and the bound of a list type."""
    element, bound = (part.strip() for part in arguments.split(",", 1))
    # A list of integers would need packing, which no restated container has.
    assert element not in UINTS, element
    return element, _limit(relay, bound)


def _root(relay: Relay, kind: str, value: Any) -> bytes:
    """The root of a JSON value under a type of the relay specification."""
    kind = relay.types.get(kind, kind)
    if kind in UINTS:
        number = int(value)
        assert 0 <= number < 2 ** (8 * UINTS[kind]), (kind, value)
        return number.to_bytes(32, "little")
    if match := BYTES.fullmatch(kind):
        data = _hex(value)
        assert len(data) == int(match[1])
        return _merkleize(_pack(data), (len(data) + 31) // 32)
    if kind in relay.containers:
        fields = relay.containers[kind]
        assert list(value) == [name for name, _ in fields], kind
        return _merkleize([_root(relay, field, value[name]) for name, field in fields], len(fields))
    match = GENERIC.fullmatch(kind)
    assert match, kind
    outer, arguments = match.groups()
    if outer == "ByteVector":
        data = _hex(value)
        assert len(data) == _limit(relay, arguments)
        return _merkleize(_pack(data), (len(data) + 31) // 32)
    if outer == "ByteList":
        data, bound = _hex(value), _limit(relay, arguments)
        assert len(data) <= bound
        return _mix_in_length(_merkleize(_pack(data), (bound + 31) // 32), len(data))
    assert outer == "List", kind
    element, bound = _list_bound(relay, arguments)
    if len(value) > bound:
        raise ValueError(f"{len(value)} items over the bound {bound}")
    roots = [_root(relay, element, item) for item in value]
    return _mix_in_length(_merkleize(roots, bound), len(roots))


def _stream(seed: int, length: int) -> bytes:
    """Bytes of a length that depend on a seed, from SHA-256 in counter mode."""
    blocks = (length + 31) // 32
    return b"".join(_sha(f"{seed}:{i}".encode()) for i in range(blocks))[:length]


def _distinct(relay: Relay, kind: str, counter: Iterator[int]) -> Any:
    """A JSON value of a type of the relay documents whose leaves all differ.

    Two fields read into each other's place then change the root.
    """
    kind = relay.types.get(kind, kind)
    if kind == "uint64":
        return str(next(counter))
    if kind == "uint256":
        # Beyond 64 bits, so that a 64-bit field cannot hold it.
        return str(2**64 + next(counter))
    if match := BYTES.fullmatch(kind):
        return "0x" + _stream(next(counter), int(match[1])).hex()
    if kind in relay.containers:
        return {name: _distinct(relay, field, counter) for name, field in relay.containers[kind]}
    match = GENERIC.fullmatch(kind)
    assert match, kind
    outer, arguments = match.groups()
    if outer == "ByteVector":
        return "0x" + _stream(next(counter), _limit(relay, arguments)).hex()
    if outer == "ByteList":
        # Two chunks, so that the packing matters.
        return "0x" + _stream(next(counter), min(_limit(relay, arguments), 33)).hex()
    assert outer == "List", kind
    element, bound = _list_bound(relay, arguments)
    return [_distinct(relay, element, counter) for _ in range(min(bound, 2))]


def _example(version: str) -> dict[str, Any]:
    """The JSON value of the submission example of a fork."""
    path = RELAY / "examples" / version / "submit_block_request.json"
    return json.loads(path.read_text())["value"]


def _completed(version: str) -> dict[str, Any]:
    """The submission example of a fork, with the key that its bid trace lacks and full blobs."""
    example = _example(version)
    if "blobs_bundle" in example:
        bundle = example["blobs_bundle"]
        # A short blob is padded with zeros to the size of a blob.
        blobs = ["0x" + _hex(blob).ljust(BLOB_SIZE, b"\0").hex() for blob in bundle["blobs"]]
        example["blobs_bundle"] = {**bundle, "blobs": blobs}
    items = list(example["message"].items())
    # The source puts the key of the proposer after that of the builder.
    at = [key for key, _ in items].index("builder_pubkey") + 1
    example["message"] = dict([*items[:at], (MISSING, PROPOSER), *items[at:]])
    return example


def _fork(version: str) -> str:
    """The Lean fork of a consensus version."""
    return consensus.consensus_version_fork(version)


def _ssz(version: str, name: str, value: Any) -> bytes:
    """The SSZ bytes that EthLib reads from a JSON value of a container at a fork."""
    return consensus.api_ssz("mainnet", _fork(version), name, value)


def _json(version: str, name: str, data: bytes) -> dict[str, Any]:
    """The JSON that EthLib writes for the bytes of a container at a fork."""
    return consensus.api_json("mainnet", _fork(version), name, data)


def _lean_root(version: str, name: str, data: bytes) -> bytes:
    """The root that EthLib gives the bytes of a container, after checking they encode again."""
    root, again = consensus.ssz_static("mainnet", _fork(version), name, data)
    assert again == data
    return root


# The parts of a submission that the relay specification restates, with the fork they start at.
PARTS = [
    ("execution_payload", "ExecutionPayload", "bellatrix"),
    ("blobs_bundle", "BlobsBundle", "deneb"),
    ("execution_requests", "ExecutionRequests", "electra"),
]
# The size of the fixed part of a submission at each fork.
FIXED_SIZES = {"bellatrix": 336, "capella": 336, "deneb": 340, "electra": 344, "fulu": 344}
# The bound that the relay documents give the consolidation requests of a payload.
CONSOLIDATIONS = "MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD"
RELAY_CONSOLIDATIONS = 1
# The bound of the mainnet preset, written out so that the recorded defect stays visible.
PRESET_CONSOLIDATIONS = 2
# The Fulu relay document bounds the proofs of a bundle by field elements.
# The Builder API bounds them by cells, of 128 per extended blob.
RELAY_PROOFS = "List[KZGProof, FIELD_ELEMENTS_PER_EXT_BLOB * MAX_BLOB_COMMITMENTS_PER_BLOCK]"
BUILDER_PROOFS = "List[KZGProof, CELLS_PER_EXT_BLOB * MAX_BLOB_COMMITMENTS_PER_BLOCK]"
CELLS_PER_EXT_BLOB = 128


def _parts(version: str) -> list[tuple[str, str]]:
    """The key and the container of each restated part that a submission holds at a fork."""
    return [
        (key, name)
        for key, name, first in PARTS
        if VERSIONS.index(first) <= VERSIONS.index(version)
    ]


def _with_preset_bound(relay: Relay) -> Relay:
    """The relay documents with the bounds of the mainnet preset and of the Builder API."""
    constants = {
        **relay.constants,
        CONSOLIDATIONS: PRESET_CONSOLIDATIONS,
        "CELLS_PER_EXT_BLOB": CELLS_PER_EXT_BLOB,
    }
    containers = {
        name: [(field, BUILDER_PROOFS if kind == RELAY_PROOFS else kind) for field, kind in fields]
        for name, fields in relay.containers.items()
    }
    return relay._replace(constants=constants, containers=containers)


@pytest.mark.parametrize("version", VERSIONS)
def test_example_parts(version: str):
    example = _example(version)
    assert list(example) == ["message", *(key for key, _ in _parts(version)), "signature"]
    for key, name in _parts(version):
        if name == "BlobsBundle" and version in SHORT_BLOBS:
            continue
        assert _json(version, name, _ssz(version, name, example[key])) == example[key]


@pytest.mark.parametrize("version", SHORT_BLOBS)
def test_example_short_blob_refused(version: str):
    bundle = _example(version)["blobs_bundle"]
    assert [len(_hex(blob)) for blob in bundle["blobs"]] == [32]
    message = f"document rejected: EthLib.Serialization.Ssz.Err.hexLength {BLOB_SIZE} 32"
    with raises(SszError, message):
        _ssz(version, "BlobsBundle", bundle)


@pytest.mark.parametrize("version", VERSIONS)
def test_example_bid_trace_refused(version: str):
    missing = f'document rejected: EthLib.Serialization.Ssz.Err.missingField "{MISSING}"'
    with raises(SszError, missing):
        _ssz(version, "BidTrace", _example(version)["message"])
    with raises(SszError, missing):
        _ssz(version, "SubmitBlockRequest", _example(version))


@pytest.mark.parametrize("fork", ["phase0", "altair", "glamsterdam"])
@pytest.mark.parametrize("name", ["BidTrace", "SubmitBlockRequest", "BuilderSubmitNewBlockRequest"])
def test_outside_relay_forks(fork: str, name: str):
    with raises(SszError, f"no container {name} at {fork}"):
        consensus.ssz_static("mainnet", fork, name, bytes(BID_TRACE_SIZE))


@pytest.mark.parametrize("version", VERSIONS)
def test_bid_trace_layout(version: str):
    relay = _relay(version)
    trace = _distinct(relay, "BidTrace", count(1))
    data = _ssz(version, "BidTrace", trace)
    assert len(data) == BID_TRACE_SIZE
    at = 0
    for name, kind in relay.containers["BidTrace"]:
        kind = relay.types.get(kind, kind)
        if kind in UINTS:
            width = UINTS[kind]
            assert data[at : at + width] == int(trace[name]).to_bytes(width, "little"), name
        else:
            width = len(_hex(trace[name]))
            assert data[at : at + width] == _hex(trace[name]), name
        at += width
    assert at == BID_TRACE_SIZE


@pytest.mark.parametrize("version", VERSIONS)
def test_submission_layout(version: str):
    submission = _completed(version)
    data = _ssz(version, "SubmitBlockRequest", submission)
    trace = _ssz(version, "BidTrace", submission["message"])
    parts = [_ssz(version, name, submission[key]) for key, name in _parts(version)]
    # The fixed part: the bid trace, one offset per variable part, then the signature.
    fixed = BID_TRACE_SIZE + OFFSET_SIZE * len(parts) + SIGNATURE_SIZE
    assert fixed == FIXED_SIZES[version]
    offsets = struct.unpack_from(f"<{len(parts)}I", data, BID_TRACE_SIZE)
    assert data[:BID_TRACE_SIZE] == trace
    assert data[fixed - SIGNATURE_SIZE : fixed] == _hex(submission["signature"])
    assert offsets[0] == fixed
    ends = [*offsets[1:], len(data)]
    assert [data[start:end] for start, end in zip(offsets, ends, strict=True)] == parts


@pytest.mark.parametrize("version", VERSIONS)
def test_submission_first_offset_refused(version: str):
    data = bytearray(_ssz(version, "SubmitBlockRequest", _completed(version)))
    fixed = FIXED_SIZES[version]
    struct.pack_into("<I", data, BID_TRACE_SIZE, fixed + 1)
    with raises(
        SszError, f"input rejected: EthLib.Serialization.Ssz.Err.firstOffset {fixed} {fixed + 1}"
    ):
        consensus.ssz_static("mainnet", _fork(version), "SubmitBlockRequest", bytes(data))


@pytest.mark.parametrize("version", VERSIONS)
def test_submission_root(version: str):
    submission = _completed(version)
    data = _ssz(version, "SubmitBlockRequest", submission)
    roots = [
        _lean_root(version, name, _ssz(version, name, submission[key]))
        for key, name in [("message", "BidTrace"), *_parts(version)]
    ]
    roots.append(_root(_relay(version), "BLSSignature", submission["signature"]))
    assert _lean_root(version, "SubmitBlockRequest", data) == _merkleize(roots, len(roots))


@pytest.mark.parametrize("version", VERSIONS)
def test_wrapped_submission(version: str):
    submission = _completed(version)
    data = _ssz(version, "SubmitBlockRequest", submission)
    wrapped = _ssz(version, "BuilderSubmitNewBlockRequest", {version: submission})
    # One variable-size field: its offset, then its bytes.
    assert wrapped == struct.pack("<I", OFFSET_SIZE) + data
    root = _lean_root(version, "SubmitBlockRequest", data)
    assert _lean_root(version, "BuilderSubmitNewBlockRequest", wrapped) == root
    assert _json(version, "BuilderSubmitNewBlockRequest", wrapped) == {
        version: _json(version, "SubmitBlockRequest", data)
    }
    field = [field for field, _ in _relay(version).containers["BuilderSubmitNewBlockRequest"]]
    assert field == [version]


@pytest.mark.parametrize(("version", "other"), list(zip(VERSIONS[1:], VERSIONS[:-1], strict=True)))
def test_wrapped_submission_other_fork_refused(version: str, other: str):
    wrapped = {other: _completed(version)}
    message = f'document rejected: EthLib.Serialization.Ssz.Err.undeclaredField "{other}"'
    with raises(SszError, message):
        _ssz(version, "BuilderSubmitNewBlockRequest", wrapped)


@pytest.mark.parametrize(
    ("version", "earlier", "field"),
    [
        ("deneb", "capella", "blobs_bundle"),
        ("electra", "deneb", "execution_requests"),
    ],
)
def test_submission_of_later_fork_refused(version: str, earlier: str, field: str):
    message = f'document rejected: EthLib.Serialization.Ssz.Err.undeclaredField "{field}"'
    with raises(SszError, message):
        _ssz(earlier, "SubmitBlockRequest", _completed(version))


def _restated(relay: Relay, version: str, name: str, value: Any) -> tuple[bytes, bytes]:
    """The roots of a restated container by the relay documents and by EthLib, with equal names."""
    data = _ssz(version, name, value)
    # The order of the keys of the JSON of EthLib carries no meaning; the roots check the order.
    assert sorted(field for field, _ in relay.containers[name]) == sorted(
        _json(version, name, data)
    )
    return _root(relay, name, value), _lean_root(version, name, data)


@pytest.mark.parametrize("version", VERSIONS)
def test_restated_containers_match(version: str):
    relay = _with_preset_bound(_relay(version))
    submission = _completed(version)
    fields = [field for field, _ in relay.containers["SubmitBlockRequest"]]
    assert fields == list(submission)
    examples = {
        "BidTrace": submission["message"],
        "SubmitBlockRequest": submission,
        **{name: submission[key] for key, name in _parts(version)},
    }
    for name, example in examples.items():
        for value in (example, _distinct(relay, name, count(1))):
            relay_root, lean_root = _restated(relay, version, name, value)
            assert relay_root == lean_root, name


@pytest.mark.parametrize("version", ["electra", "fulu"])
def test_restated_requests_differ(version: str):
    relay = _relay(version)
    assert relay.constants[CONSOLIDATIONS] == RELAY_CONSOLIDATIONS
    assert consensus.preset("mainnet")[CONSOLIDATIONS] == PRESET_CONSOLIDATIONS
    requests = _completed(version)["execution_requests"]
    relay_root, lean_root = _restated(relay, version, "ExecutionRequests", requests)
    # The bound sets the depth of the tree of the list, so the two roots differ.
    assert relay_root != lean_root
    # With the bound of the preset in place of that of the documents, the roots agree.
    assert _root(_with_preset_bound(relay), "ExecutionRequests", requests) == lean_root


def test_restated_blobs_bundle_differs():
    relay = _relay("fulu")
    assert dict(relay.containers["BlobsBundle"])["proofs"] == RELAY_PROOFS
    bundle = _completed("fulu")["blobs_bundle"]
    relay_root, lean_root = _restated(relay, "fulu", "BlobsBundle", bundle)
    # The bound sets the depth of the tree of the proofs, so the two roots differ.
    assert relay_root != lean_root
    # With the bound of the Builder API in place of that of the document, the roots agree.
    assert _root(_with_preset_bound(relay), "BlobsBundle", bundle) == lean_root


@pytest.mark.parametrize("version", ["electra", "fulu"])
def test_two_consolidations(version: str):
    relay = _relay(version)
    requests = _completed(version)["execution_requests"]
    (consolidation,) = requests["consolidations"]
    two = {**requests, "consolidations": [consolidation] * PRESET_CONSOLIDATIONS}
    data = _ssz(version, "ExecutionRequests", two)
    assert _root(_with_preset_bound(relay), "ExecutionRequests", two) == _lean_root(
        version, "ExecutionRequests", data
    )
    # A relay that follows its documents refuses the requests that the consensus layer accepts.
    with raises(ValueError, f"{PRESET_CONSOLIDATIONS} items over the bound {RELAY_CONSOLIDATIONS}"):
        _root(relay, "ExecutionRequests", two)
    three = {**requests, "consolidations": [consolidation] * (PRESET_CONSOLIDATIONS + 1)}
    message = (
        "document rejected: EthLib.Serialization.Ssz.Err.documentOverLimit "
        f"{PRESET_CONSOLIDATIONS} {PRESET_CONSOLIDATIONS + 1}"
    )
    with raises(SszError, message):
        _ssz(version, "ExecutionRequests", three)


# The key under which the tests serve a bid: the relay source does not fix it.
RELAY_KEY = bytes(range(48))
# The fields of a payload that its header holds as roots, with the type of the list.
ROOTED = {
    "transactions": "List[Transaction, MAX_TRANSACTIONS_PER_PAYLOAD]",
    "withdrawals": "List[Withdrawal, MAX_WITHDRAWALS_PER_PAYLOAD]",
}


def _served(version: str, submission: dict[str, Any]) -> dict[str, Any]:
    """The JSON of the bid that EthLib serves from a submission under the key of the tests."""
    data = _ssz(version, "SubmitBlockRequest", submission)
    bid = consensus.relay_submission_bid("mainnet", _fork(version), data, RELAY_KEY)
    return _json(version, "BuilderBid", bid)


@pytest.mark.parametrize("version", VERSIONS)
def test_served_bid(version: str):
    relay = _with_preset_bound(_relay(version))
    for submission in (_completed(version), _distinct(relay, "SubmitBlockRequest", count(1))):
        served = _served(version, submission)
        payload = submission["execution_payload"]
        header = {key: value for key, value in payload.items() if key not in ROOTED}
        for key in ROOTED.keys() & payload.keys():
            header[f"{key}_root"] = "0x" + _root(relay, ROOTED[key], payload[key]).hex()
        assert served["header"] == header
        assert served["value"] == submission["message"]["value"]
        assert served["pubkey"] == "0x" + RELAY_KEY.hex()
        expected = {"header", "value", "pubkey"}
        if "blobs_bundle" in submission:
            assert served["blob_kzg_commitments"] == submission["blobs_bundle"]["commitments"]
            expected.add("blob_kzg_commitments")
        if "execution_requests" in submission:
            assert served["execution_requests"] == submission["execution_requests"]
            expected.add("execution_requests")
        assert set(served) == expected


@pytest.mark.parametrize("fork", ["altair", "glamsterdam"])
def test_served_bid_outside_relay_forks(fork: str):
    with raises(SszError, f"no Relay API submissions at {fork}"):
        consensus.relay_submission_bid("mainnet", fork, b"", RELAY_KEY)


# One withdrawal of 32 ETH, in Wei, which each example payload pays to the proposer's fee recipient.
WITHDRAWN = 32 * 10**18
# The forks of the check of the value of a bid.
BID_VALUE_VERSIONS = ["deneb", "electra", "fulu"]


def _bid_value_check(version: str, recipient: bytes | None = None) -> Callable[[int, int], bool]:
    """The check of a bid value against the payload of the example, by value and balance change."""
    example = _completed(version)
    payload = _ssz(version, "ExecutionPayload", example["execution_payload"])
    if recipient is None:
        recipient = _hex(example["message"]["proposer_fee_recipient"])
    return partial(consensus.relay_verify_bid_value, "mainnet", _fork(version), payload, recipient)


@pytest.mark.parametrize("version", BID_VALUE_VERSIONS)
def test_bid_value_excludes_withdrawals(version: str):
    check = _bid_value_check(version)
    withdrawals = _completed(version)["execution_payload"]["withdrawals"]
    assert [int(w["amount"]) for w in withdrawals] == [32 * 10**9]
    # The builder pays 1 ETH, so the balance of the fee recipient grows by 33 ETH.
    assert check(10**18, 10**18 + WITHDRAWN)
    # Read without converting Gwei to Wei, the withdrawal would count as 32 * 10**9 Wei.
    assert not check(10**18 + WITHDRAWN - 32 * 10**9, 10**18 + WITHDRAWN)
    assert not check(10**18, 10**18 + WITHDRAWN - 1)


@pytest.mark.parametrize("version", BID_VALUE_VERSIONS)
def test_bid_value_below_the_withdrawals(version: str):
    # A balance change below the withdrawals is a subtraction below zero, which fails.
    check = _bid_value_check(version)
    assert check(0, WITHDRAWN)
    assert not check(0, WITHDRAWN - 1)
    # A subtraction modulo 2**256 would give 2**256 - 1 here, and pass.
    assert not check(2**256 - 1, WITHDRAWN - 1)


@pytest.mark.parametrize("version", BID_VALUE_VERSIONS)
def test_bid_value_other_recipient(version: str):
    # No withdrawal goes to another address, so the value is the whole balance change.
    check = _bid_value_check(version, bytes(20))
    assert check(10**18, 10**18)
    assert not check(10**18, 10**18 + WITHDRAWN)


@pytest.mark.parametrize("fork", ["shapella", "glamsterdam"])
def test_bid_value_outside_its_forks(fork: str):
    with raises(SszError, f"no Relay API bid value check at {fork}"):
        consensus.relay_verify_bid_value("mainnet", fork, b"", bytes(20), 0, 0)


# The pinned minimal Fulu state, whose lookahead names the proposers of two epochs.
FULU_STATE = (
    Path(__file__).resolve().parents[4]
    / "tests/consensus/light_client/minimal/fulu/light_client/single_merkle_proof"
    / "BeaconState/current_sync_committee_merkle_proof/object.ssz_snappy"
)
# Two validators of that state: one that registers, one that does not.
REGISTERED = 7
UNREGISTERED = 9
# The slots of an epoch in the minimal preset.
SLOTS_PER_EPOCH = 8
# A slot inside an epoch, neither its first slot nor slot 0.
INNER_SLOT = 3 * SLOTS_PER_EPOCH + 2


@cache
def _fulu_state() -> bytes:
    """The SSZ bytes of the pinned Fulu state."""
    return snappy.decompress(FULU_STATE.read_bytes())


def _state_json(state: bytes) -> dict[str, Any]:
    """The JSON of a minimal Fulu state."""
    return consensus.api_json("minimal", _fork("fulu"), "BeaconState", state)


def _registration(pubkey: str) -> dict[str, Any]:
    """The JSON of a signed registration of a key; the list does not check the signature."""
    message = {
        "fee_recipient": "0x" + "11" * 20,
        "gas_limit": "30000000",
        "timestamp": "100",
        "pubkey": pubkey,
    }
    return {"message": message, "signature": "0x" + "cd" * 96}


def _listed(state: bytes, registrations: list[dict[str, Any]]) -> list[dict[str, Any]]:
    """The entries that a relay lists from a minimal Fulu state and signed registrations."""
    fork = _fork("fulu")
    registry = [
        consensus.api_ssz("minimal", fork, "SignedValidatorRegistrationV1", registration)
        for registration in registrations
    ]
    return consensus.relay_validators("minimal", fork, state, registry)


def _first_slot(document: dict[str, Any]) -> int:
    """The first slot of the current epoch of a state."""
    return int(document["slot"]) // SLOTS_PER_EPOCH * SLOTS_PER_EPOCH


def test_relay_validators_follow_the_lookahead():
    state = _fulu_state()
    document = _state_json(state)
    lookahead = [int(index) for index in document["proposer_lookahead"]]
    assert len(lookahead) == 2 * SLOTS_PER_EPOCH
    registrations = [_registration(validator["pubkey"]) for validator in document["validators"]]
    first = _first_slot(document)
    # With every validator registered, each slot of the two epochs lists its proposer.
    assert _listed(state, registrations) == [
        {"slot": str(first + offset), "validator_index": str(index), "entry": registrations[index]}
        for offset, index in enumerate(lookahead)
    ]
    # With no registration, the list is empty.
    assert _listed(state, []) == []


def test_relay_validators_omit_unregistered_slots():
    document = _state_json(_fulu_state())
    per_epoch = SLOTS_PER_EPOCH
    # One validator proposes every slot, except the second slot of each epoch.
    lookahead = [UNREGISTERED] * (2 * per_epoch)
    lookahead[1] = lookahead[per_epoch + 1] = REGISTERED
    # An index with no validator names no key, so its slot has no entry either.
    lookahead[3] = len(document["validators"])
    document["proposer_lookahead"] = [str(index) for index in lookahead]
    # Inside an epoch, so the list starts at the first slot of that epoch, not at the state's.
    document["slot"] = str(INNER_SLOT)
    state = consensus.api_ssz("minimal", _fork("fulu"), "BeaconState", document)
    registration = _registration(document["validators"][REGISTERED]["pubkey"])
    first = _first_slot(document)
    # Only the slots of the registered validator have an entry, both within the two epochs.
    assert _listed(state, [registration]) == [
        {"slot": str(slot), "validator_index": str(REGISTERED), "entry": registration}
        for slot in (first + 1, first + per_epoch + 1)
    ]


@pytest.mark.parametrize("fork", ["pectra", "glamsterdam"])
def test_relay_validators_outside_fulu(fork: str):
    with raises(SszError, f"no Relay API list of validators at {fork}"):
        consensus.relay_validators("minimal", fork, b"", [])


# The two numbers that a delivered payload adds to a bid trace, and the two timestamps of a bid.
NUMBERS = {"block_number": "7", "num_tx": "1"}
TIMESTAMPS = {"timestamp": "1700000000", "timestamp_ms": "1700000000123"}


def _delivered(version: str, **changes: str) -> dict[str, Any]:
    """A delivered payload: the completed bid trace of an example, with the two numbers."""
    return {**_completed(version)["message"], **NUMBERS, **changes}


def _received(version: str, **changes: str) -> dict[str, Any]:
    """A received bid: a delivered payload of an example, with the two timestamps."""
    return {**_delivered(version), **TIMESTAMPS, **changes}


@pytest.mark.parametrize("version", VERSIONS)
def test_delivered_payload_round_trip(version: str):
    document = _delivered(version)
    assert consensus.relay_delivered_payload(document) == document


@pytest.mark.parametrize("version", VERSIONS)
@pytest.mark.parametrize("timestamp", ["0", "-5", "9223372036854775807", "-9223372036854775808"])
def test_received_bid_round_trip(version: str, timestamp: str):
    document = _received(version, timestamp=timestamp)
    assert consensus.relay_received_bid(document) == document


def test_delivered_payload_refuses_a_timestamp():
    message = 'document rejected: EthLib.Serialization.Ssz.Err.undeclaredField "timestamp"'
    with raises(SszError, message):
        consensus.relay_delivered_payload(_received("fulu"))


@pytest.mark.parametrize("missing", ["timestamp", "timestamp_ms"])
def test_received_bid_needs_both_timestamps(missing: str):
    document = _received("fulu")
    del document[missing]
    message = f'document rejected: EthLib.Serialization.Ssz.Err.missingField "{missing}"'
    with raises(SszError, message):
        consensus.relay_received_bid(document)


@pytest.mark.parametrize("key", ["timestamp", "timestamp_ms"])
@pytest.mark.parametrize(
    "timestamp", ["+1", "01", "-0", "1_000", "", "9223372036854775808", "-9223372036854775809", 5]
)
def test_received_bid_refuses_other_spellings(key: str, timestamp: str | int):
    document: dict[str, Any] = _received("fulu")
    document[key] = timestamp
    with raises(SszError, "document rejected: EthLib.Serialization.Ssz.Err.typeMismatch"):
        consensus.relay_received_bid(document)


# A parent hash that differs from the block hash, which the examples set equal.
PARENT = "0x" + "11" * 32


def test_delivered_filters():
    # The slot differs from the block number 7, so a filter that reads the wrong field fails.
    document = _delivered("fulu", slot="5", parent_hash=PARENT)
    builder = _hex(document["builder_pubkey"])
    assert consensus.relay_delivered_keeps(document)
    assert consensus.relay_delivered_keeps(document, slot=5)
    assert not consensus.relay_delivered_keeps(document, slot=6)
    assert not consensus.relay_delivered_keeps(document, slot=7)
    assert consensus.relay_delivered_keeps(document, slot=5, builder_pubkey=builder, block_number=7)
    assert not consensus.relay_delivered_keeps(document, slot=5, block_number=8)
    assert consensus.relay_delivered_keeps(document, proposer_pubkey=_hex(PROPOSER))
    assert not consensus.relay_delivered_keeps(document, proposer_pubkey=builder)
    assert not consensus.relay_delivered_keeps(document, builder_pubkey=_hex(PROPOSER))
    assert consensus.relay_delivered_keeps(document, block_hash=_hex(document["block_hash"]))
    assert not consensus.relay_delivered_keeps(document, block_hash=_hex(PARENT))


def test_received_filters():
    document = _received("fulu", slot="5", parent_hash=PARENT)
    builder = _hex(document["builder_pubkey"])
    assert consensus.relay_received_keeps(document)
    assert consensus.relay_received_keeps(document, slot=5, block_number=7)
    assert not consensus.relay_received_keeps(document, slot=6)
    assert not consensus.relay_received_keeps(document, block_number=8)
    assert consensus.relay_received_keeps(document, builder_pubkey=builder)
    assert not consensus.relay_received_keeps(document, builder_pubkey=_hex(PROPOSER))
    assert consensus.relay_received_keeps(document, block_hash=_hex(document["block_hash"]))
    assert not consensus.relay_received_keeps(document, block_hash=_hex(PARENT))


def test_filters_read_the_entry():
    missing = 'document rejected: EthLib.Serialization.Ssz.Err.missingField "slot"'
    with raises(SszError, missing):
        consensus.relay_delivered_keeps({})
    # A received bid is not a delivered payload, so the delivered filters refuse it.
    undeclared = 'document rejected: EthLib.Serialization.Ssz.Err.undeclaredField "timestamp"'
    with raises(SszError, undeclared):
        consensus.relay_delivered_keeps(_received("fulu"))


def test_filters_check_their_widths():
    document = _delivered("fulu")
    with raises(SszError, "expected 32 bytes, got 31"):
        consensus.relay_delivered_keeps(document, block_hash=bytes(31))
    with raises(SszError, "expected 48 bytes, got 47"):
        consensus.relay_received_keeps(_received("fulu"), builder_pubkey=bytes(47))
    with raises(SszError, f"expected an int below {2**64}, got {2**64}"):
        consensus.relay_delivered_keeps(document, slot=2**64)


def test_sort_delivered():
    low = _delivered("fulu", value="1")
    high = _delivered("fulu", value="3")
    tie = _delivered("fulu", value="3", slot="9")
    assert consensus.relay_sort_delivered("-value", [low, high]) == [high, low]
    assert consensus.relay_sort_delivered("value", [high, low]) == [low, high]
    # Payloads of equal value keep their order, in both orders.
    assert consensus.relay_sort_delivered("-value", [low, tie, high]) == [tie, high, low]
    assert consensus.relay_sort_delivered("value", [tie, high]) == [tie, high]
    assert consensus.relay_sort_delivered("value", []) == []


def test_sort_delivered_compares_numbers():
    # Values that sort another way as text, and one past 64 bits.
    nine, ten, huge = (_delivered("fulu", value=str(v)) for v in (9, 10, 2**200))
    assert consensus.relay_sort_delivered("value", [huge, ten, nine]) == [nine, ten, huge]
    assert consensus.relay_sort_delivered("-value", [nine, huge, ten]) == [huge, ten, nine]


def test_sort_delivered_refuses_another_order():
    with raises(SszError, "unknown order VALUE"):
        # A wrong type on purpose: the test asserts the runtime rejection.
        consensus.relay_sort_delivered("VALUE", [])  # ty: ignore[invalid-argument-type]
    missing = 'document rejected: EthLib.Serialization.Ssz.Err.missingField "slot"'
    with raises(SszError, missing):
        consensus.relay_sort_delivered("value", [{}])
