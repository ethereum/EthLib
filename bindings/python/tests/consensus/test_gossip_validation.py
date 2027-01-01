"""The gossip validation of EthLib against the gossip validation vectors."""

import hashlib
from collections.abc import Callable, Generator
from contextlib import contextmanager
from functools import cache
from pathlib import Path
from typing import Any, TypedDict

import pytest

import archives
import yaml_values
from ethlib import JsonValue, consensus
from ethlib.networking import snappy
from json_values import as_bool, as_int, as_list, as_object, as_str
from raising import raises

from .rejections import DECODE_ERROR
from .test_data_column import replacements
from .test_fork import NAMES as FORKS

FILES = Path(__file__).resolve().parents[4] / "tests" / "consensus" / "gossip"

# The topics that EthLib validates, with the first fork of their cases.
TOPICS = {
    "attester_slashing": "phase0",
    "proposer_slashing": "phase0",
    "voluntary_exit": "phase0",
    "beacon_block": "phase0",
    "beacon_attestation": "phase0",
    "beacon_aggregate_and_proof": "phase0",
    "sync_committee_message": "altair",
    "sync_committee_contribution_and_proof": "altair",
    "bls_to_execution_change": "capella",
    "blob_sidecar": "deneb",
    "data_column_sidecar": "fulu",
    "partial_data_column_sidecar": "fulu",
    "proposer_preferences": "gloas",
    "execution_payload_envelope": "gloas",
    "payload_attestation_message": "gloas",
    "execution_payload_bid": "gloas",
}
SPECIFIED = (
    "phase0",
    "altair",
    "bellatrix",
    "capella",
    "deneb",
    "electra",
    "fulu",
    "gloas",
    "heze",
)
# The topics whose cases stop before the last fork of `SPECIFIED`, with their last fork.
# Blob sidecars travel only at Deneb and Electra.
LAST = {"blob_sidecar": "electra"}

# The release archives that hold the cases.
ARCHIVES = {
    "minimal": "consensus-specs/v1.7.4/minimal",
    "mainnet": "consensus-specs/v1.7.4/mainnet",
}


# The topics of the messages that a case of another topic sends, by the prefix of their file.
# A bid case can send proposer preferences before the bid.
MESSAGE_TOPICS = {
    "proposer_preferences": "proposer_preferences",
}

# The statuses of a payload, as the specification numbers them.
_STATUSES = {"VALID": 0, "INVALIDATED": 1, "NOT_VALIDATED": 2}


def runs(fork: str, handler: str) -> bool:
    """Whether EthLib runs the cases of a gossip handler at a fork."""
    topic = handler.removeprefix("gossip_")
    return (
        fork in SPECIFIED
        and topic in TOPICS
        and SPECIFIED.index(TOPICS[topic])
        <= SPECIFIED.index(fork)
        <= SPECIFIED.index(LAST.get(topic, "heze"))
    )


def _hex(value: str) -> bytes:
    return bytes.fromhex(value.removeprefix("0x"))


def read(case: Path, name: str) -> bytes:
    """The bytes of an SSZ file of a case, without the Snappy framing."""
    return snappy.decompress((case / f"{name}.ssz_snappy").read_bytes())


class _GossipMessageFields(TypedDict):
    """The fields of every message of a gossip case: the file of its bytes and its outcome."""

    message: str
    expected: str


class GossipMessage(_GossipMessageFields, total=False):
    """A message of a gossip case, as its meta file gives it."""

    current_time_ms: int
    subnet_id: int
    reason: str
    # A partial sidecar names its column and the file of its group.
    column_index: int
    group_id: str


class _GossipBlockFields(TypedDict):
    """The field of every block of a gossip case: the file of its bytes."""

    block: str


class GossipBlock(_GossipBlockFields, total=False):
    """A block of the store of a gossip case, as its meta file gives it."""

    failed: bool
    pending: bool
    payload: str
    payload_status: str
    late: bool


class PartialHeader(TypedDict):
    """A header of a partial sidecar that the node validated before the case."""

    block_root: str
    header: str


class _GossipMetaFields(TypedDict):
    """The fields of every meta file of a gossip case."""

    topic: str
    messages: list[GossipMessage]
    # The first block is the anchor.
    blocks: list[GossipBlock]


class GossipMeta(_GossipMetaFields, total=False):
    """The meta file of a gossip case."""

    bls_setting: int
    seen_partial_data_column_headers: list[PartialHeader]


def _gossip_message(value: JsonValue) -> GossipMessage:
    """A message of a meta file, read field by field; a field of another type raises TypeError."""
    fields = as_object(value)
    message: GossipMessage = {
        "message": as_str(fields, "message"),
        "expected": as_str(fields, "expected"),
    }
    for key in ("current_time_ms", "subnet_id", "column_index"):
        if key in fields:
            message[key] = as_int(fields, key)
    for key in ("reason", "group_id"):
        if key in fields:
            message[key] = as_str(fields, key)
    return message


def _gossip_block(value: JsonValue) -> GossipBlock:
    """A block of a meta file, read field by field; a field of another type raises TypeError."""
    fields = as_object(value)
    block: GossipBlock = {"block": as_str(fields, "block")}
    for key in ("failed", "pending", "late"):
        if key in fields:
            block[key] = as_bool(fields, key)
    for key in ("payload", "payload_status"):
        if key in fields:
            block[key] = as_str(fields, key)
    return block


def _partial_header(value: JsonValue) -> PartialHeader:
    """A header that a meta file names; a field of another type raises TypeError."""
    return {"block_root": as_str(value, "block_root"), "header": as_str(value, "header")}


def gossip_meta(case: Path) -> GossipMeta:
    """The meta file of a gossip case, field by field; a field of another type raises TypeError."""
    fields = as_object(yaml_values.load(case / "meta.yaml"))
    meta: GossipMeta = {
        "topic": as_str(fields, "topic"),
        "messages": [_gossip_message(message) for message in as_list(fields, "messages")],
        "blocks": [_gossip_block(block) for block in as_list(fields, "blocks")],
    }
    if "bls_setting" in fields:
        meta["bls_setting"] = as_int(fields, "bls_setting")
    if "seen_partial_data_column_headers" in fields:
        headers = as_list(fields, "seen_partial_data_column_headers")
        meta["seen_partial_data_column_headers"] = [_partial_header(each) for each in headers]
    return meta


def _partial_messages(case: Path, meta: GossipMeta) -> list[tuple[int, int, bytes]]:
    """
    The partial messages of a case, after the headers that the node validated before it.

    Each message starts with its kind, 1 for such a header and 0 for a sidecar.

    The group of the message follows: the root of its block, and from Gloas its slot.

    The column of a sidecar takes the place of the subnet.
    """
    headers = [
        (0, 0, b"\x01" + _hex(entry["block_root"]) + read(case, entry["header"]))
        for entry in meta.get("seen_partial_data_column_headers", [])
    ]
    sidecars = [
        (
            message.get("current_time_ms", 0),
            message["column_index"],
            b"\x00" + read(case, message["group_id"]) + read(case, message["message"]),
        )
        for message in meta["messages"]
    ]
    return headers + sidecars


class CaseStore(TypedDict):
    """The arguments of a case that build its store."""

    anchor_state: bytes
    anchor_block: bytes
    verify: bool
    config: dict[str, Any] | None
    blocks: list[tuple[int, int | None, bytes, bytes, bool]]


def case_store(preset: str, case: Path, meta: GossipMeta) -> CaseStore:
    """The arguments of a case that build its store, its configuration and its signature checks."""
    blocks = [
        (
            1 if entry.get("failed", False) else 2 if entry.get("pending", False) else 0,
            _STATUSES.get(entry.get("payload_status")),
            read(case, entry["block"]),
            read(case, entry["payload"]) if "payload" in entry else b"",
            entry.get("late", False),
        )
        for entry in meta["blocks"][1:]
    ]
    # Kind 3 gives the anchor again, for the envelope of its payload.
    anchor = meta["blocks"][0]
    if "payload" in anchor:
        blocks.insert(
            0, (3, None, read(case, anchor["block"]), read(case, anchor["payload"]), False)
        )
    config_file = case / "config.yaml"
    return {
        "anchor_state": read(case, "state"),
        "anchor_block": read(case, anchor["block"]),
        # Setting 2 marks placeholder signatures, which the case must not check.
        "verify": meta.get("bls_setting", 0) != 2,
        "config": (
            replacements(as_object(yaml_values.load(config_file)), preset)
            if config_file.exists()
            else None
        ),
        "blocks": blocks,
    }


@contextmanager
def gossip_input(count: int, check_store: Callable[[], object]) -> Generator[None, None, None]:
    """Attribute a decode error to a single message only if the store alone succeeds."""
    try:
        yield
    except consensus.ForkChoiceError as error:
        if error.code == 0 and str(error).startswith(DECODE_ERROR) and count == 1:
            check_store()
            raise archives.MismatchError(f"gossip {error}") from error
        raise


def run_case(preset: str, fork: str, case: Path) -> None:
    """Validate the messages of a case in turn, and compare each outcome and reason."""
    meta = gossip_meta(case)
    if meta["topic"] == "partial_data_column_sidecar":
        messages = _partial_messages(case, meta)
    else:
        messages = [
            (
                message.get("current_time_ms", 0),
                message.get("subnet_id", 0),
                read(case, message["message"]),
                MESSAGE_TOPICS.get(message["message"].rsplit("_0x", 1)[0], ""),
            )
            for message in meta["messages"]
        ]
    store = case_store(preset, case, meta)
    with gossip_input(
        len(messages),
        lambda: consensus.gossip_validation(
            name=preset, fork=FORKS[fork], topic=meta["topic"], messages=[], **store
        ),
    ):
        outcomes = consensus.gossip_validation(
            name=preset, fork=FORKS[fork], topic=meta["topic"], messages=messages, **store
        )
    expected = [(message["expected"], message.get("reason")) for message in meta["messages"]]
    assert outcomes == expected


@cache
def _disagreements() -> dict[tuple[str, str | None], dict[str, str]]:
    """The cases of consensus-spec-tests on which EthLib knowingly disagrees."""
    return archives.disagreements("consensus-spec-tests")


def disagreement(path: str) -> list[pytest.MarkDecorator]:
    """The mark of a case on which EthLib knowingly disagrees, which must then fail."""
    listed = _disagreements().get((f"tests/{path}", None))
    if listed is None:
        return []
    return [archives.expected_failure(listed)]


def _cases() -> list[pytest.ParameterSet]:
    """Every vendored case, as its preset, fork and directory."""
    cases = []
    for meta in sorted(FILES.rglob("meta.yaml")):
        case = meta.parent
        preset, fork = case.relative_to(FILES).parts[:2]
        path = case.relative_to(FILES).as_posix()
        cases.append(pytest.param(preset, fork, case, id=path, marks=disagreement(path)))
    return cases


def _archive_cases() -> list[pytest.ParameterSet]:
    """Every case of the archives for a topic that EthLib validates, when the cache is set."""
    if archives.CACHE is None:
        return []
    cases = []
    for preset, name in ARCHIVES.items():
        base = (
            archives.unpack(name, *(f"tests/{preset}/{fork}/networking" for fork in SPECIFIED))
            / "tests"
            / preset
        )
        for meta in sorted(base.glob("*/networking/gossip_*/*/*/meta.yaml")):
            case = meta.parent
            fork, _, handler = case.relative_to(base).parts[:3]
            if runs(fork, handler):
                path = f"{preset}/{case.relative_to(base).as_posix()}"
                marks = [
                    pytest.mark.archive(name),
                    *disagreement(path),
                ]
                cases.append(pytest.param(preset, fork, case, id=path, marks=marks))
    # An empty list would skip the test in silence, so a wrong path in an archive fails here.
    if not cases:
        raise LookupError("the archives hold no gossip validation case")
    return cases


def test_digests():
    lines = (FILES / "SHA256SUMS").read_text().splitlines()
    entries = [line.split() for line in lines if line and not line.startswith("#")]
    assert len(entries) == sum(
        1 for path in FILES.rglob("*") if path.is_file() and path.name != "SHA256SUMS"
    )
    for digest, name in entries:
        assert hashlib.sha256((FILES / name).read_bytes()).hexdigest() == digest, name


@pytest.mark.parametrize("preset, fork, case", _cases())
def test_case(preset, fork, case):
    assert runs(fork, case.parts[-3])
    run_case(preset, fork, case)


@archives.parametrize("preset, fork, case", _archive_cases)
def test_archive_case(preset, fork, case):
    run_case(preset, fork, case)


def valid_case(handler: str) -> Path:
    """The vendored Capella case of a handler with one valid message."""
    return (
        FILES
        / "minimal"
        / "capella"
        / "networking"
        / handler
        / "pyspec_tests"
        / (f"{handler}__valid")
    )


# The minimal Capella cases in v1.7.4 supply real signatures at slot 0.
# As in consensus-specs#6110, keep the committee and let the head report the preceding version.
@pytest.mark.parametrize(
    "handler,reason",
    [
        ("gossip_sync_committee_message", "invalid sync committee message signature"),
        ("gossip_sync_committee_contribution_and_proof", "invalid selection proof signature"),
    ],
)
def test_sync_committee_fork_version(handler: str, reason: str) -> None:
    case = valid_case(handler)
    meta = gossip_meta(case)
    store = case_store("minimal", case, meta)
    assert store["verify"]
    config = store["config"]
    assert config is not None
    first = meta["messages"][0]
    data = read(case, first["message"])
    messages = [(first["current_time_ms"], first.get("subnet_id", 0), data)]
    fork = FORKS["capella"]
    # Delay Capella by one epoch so that the signatures use the wrong version for the slot.
    store["config"] = {**config, "CAPELLA_FORK_EPOCH": "1"}
    assert consensus.gossip_validation(
        name="minimal", fork=fork, topic=meta["topic"], messages=messages, **store
    ) == [("reject", reason)]

    # Restore the schedule and change only the version in the head and the resulting state root.
    store["config"] = config
    state = consensus.api_json("minimal", fork, "BeaconState", store["anchor_state"])
    state["fork"]["current_version"] = config["BELLATRIX_FORK_VERSION"]
    store["anchor_state"] = consensus.api_ssz("minimal", fork, "BeaconState", state)
    root, _ = consensus.ssz_static("minimal", fork, "BeaconState", store["anchor_state"])
    block = consensus.api_json("minimal", fork, "SignedBeaconBlock", store["anchor_block"])
    block["message"]["state_root"] = "0x" + root.hex()
    store["anchor_block"] = consensus.api_ssz("minimal", fork, "SignedBeaconBlock", block)
    assert consensus.gossip_validation(
        name="minimal", fork=fork, topic=meta["topic"], messages=messages, **store
    ) == [("valid", None)]

    if handler == "gossip_sync_committee_contribution_and_proof":
        # Validator i of this fixture has secret key i + 1.
        proof = consensus.api_json("minimal", fork, "SignedContributionAndProof", data)["message"]
        contribution = proof["contribution"]
        selection = int(contribution["slot"]).to_bytes(8, "little") + int(
            contribution["subcommittee_index"]
        ).to_bytes(8, "little")
        signature = consensus.get_validator_signature(
            "minimal",
            fork,
            store["anchor_state"],
            "sync_committee_selection_proof",
            selection,
            (int(proof["aggregator_index"]) + 1).to_bytes(32, "big"),
            config,
        )
        assert signature == _hex(proof["selection_proof"])


def test_unknown_topic():
    case = valid_case("gossip_voluntary_exit")
    with raises(
        consensus.ForkChoiceError,
        "gossip validation of the topic light_client_optimistic_update at shapella is not yet "
        "specified",
    ) as info:
        consensus.gossip_validation(
            "minimal",
            "shapella",
            read(case, "state"),
            b"",
            "light_client_optimistic_update",
            [],
        )
    assert info.value.code == 0


# The v1.7.4 minimal fixtures supply the anchor states, blocks and valid gossip messages.
# The expected outcomes follow the rule and tests of consensus-specs#5895, which the pin includes.
# The two slots are its far-future slots, whose start times do not fit in 64 bits.
@pytest.mark.parametrize(
    "fork,topic,kind,reason",
    [
        ("phase0", "beacon_block", "SignedBeaconBlock", "block is from a future slot"),
        (
            "altair",
            "sync_committee_message",
            "SyncCommitteeMessage",
            "message is not for the current slot",
        ),
        (
            "capella",
            "beacon_aggregate_and_proof",
            "SignedAggregateAndProof",
            "attestation slot not within propagation range",
        ),
        (
            "deneb",
            "beacon_aggregate_and_proof",
            "SignedAggregateAndProof",
            "aggregate slot is from a future slot",
        ),
        (
            "gloas",
            "proposer_preferences",
            "SignedProposerPreferences",
            "proposer for the proposal slot is not yet known",
        ),
    ],
)
def test_far_future_slot(fork: str, topic: str, kind: str, reason: str) -> None:
    handler = f"gossip_{topic}"
    suffix = "valid_block" if topic == "beacon_block" else "valid"
    case = (
        FILES / "minimal" / fork / "networking" / handler / "pyspec_tests" / f"{handler}__{suffix}"
    )
    meta = gossip_meta(case)
    first = meta["messages"][0]
    message = consensus.api_json("minimal", FORKS[fork], kind, read(case, first["message"]))
    messages = []
    for slot in (2**63, 2**64 - 1):
        if topic == "beacon_aggregate_and_proof":
            data = message["message"]["aggregate"]["data"]
            data["target"]["epoch"] = str(slot // 8)  # SLOTS_PER_EPOCH on minimal.
            data["slot"] = str(slot)
        elif topic == "sync_committee_message":
            message["slot"] = str(slot)
        elif topic == "proposer_preferences":
            message["message"]["proposal_slot"] = str(slot)
        else:
            message["message"]["slot"] = str(slot)
        encoded = consensus.api_ssz("minimal", FORKS[fork], kind, message)
        messages.append((first["current_time_ms"], first.get("subnet_id", 0), encoded))
    assert consensus.gossip_validation(
        name="minimal",
        fork=FORKS[fork],
        topic=meta["topic"],
        messages=messages,
        **case_store("minimal", case, meta),
    ) == [("ignore", reason)] * len(messages)


# The clock check runs before the committee index and subnet checks, so it ignores a future vote.
# These cases start at genesis time 0, so at time 0 every later slot is a future slot.
# At the time of each case, the pinned fixtures still check that the vote is rejected.
@pytest.mark.parametrize(
    "fork, future",
    [
        ("altair", "attestation slot not within propagation range"),
        ("deneb", "attestation slot is from a future slot"),
        ("electra", "attestation slot is from a future slot"),
    ],
)
@pytest.mark.parametrize(
    "handler, check",
    [
        ("gossip_beacon_attestation", "reject_committee_index_out_of_range"),
        ("gossip_beacon_attestation", "reject_wrong_subnet"),
        ("gossip_beacon_aggregate_and_proof", "reject_committee_index_out_of_range"),
    ],
)
def test_committee_checks_after_clock(fork: str, future: str, handler: str, check: str) -> None:
    case = (
        FILES / "minimal" / fork / "networking" / handler / "pyspec_tests" / f"{handler}__{check}"
    )
    meta = gossip_meta(case)
    first = meta["messages"][0]
    message = (0, first.get("subnet_id", 0), read(case, first["message"]))
    # From Deneb the aggregate topic names its own future slot.
    if handler == "gossip_beacon_aggregate_and_proof" and fork != "altair":
        future = "aggregate slot is from a future slot"
    assert consensus.gossip_validation(
        name="minimal",
        fork=FORKS[fork],
        topic=meta["topic"],
        messages=[message],
        **case_store("minimal", case, meta),
    ) == [("ignore", future)]


# At time 0 a valid vote is ignored, with a committee index of 2^64 - 1 and on another subnet too.
@pytest.mark.parametrize(
    "fork, kind, future",
    [
        ("phase0", "Attestation", "attestation slot not within propagation range"),
        ("gloas", "SingleAttestation", "attestation slot is from a future slot"),
    ],
)
def test_future_vote_with_wrong_committee(fork: str, kind: str, future: str) -> None:
    handler = "gossip_beacon_attestation"
    case = FILES / "minimal" / fork / "networking" / handler / "pyspec_tests" / f"{handler}__valid"
    meta = gossip_meta(case)
    first = meta["messages"][0]
    subnet = first["subnet_id"]
    data = read(case, first["message"])
    vote = consensus.api_json("minimal", FORKS[fork], kind, data)
    if kind == "Attestation":
        vote["data"]["index"] = str(2**64 - 1)
    else:
        vote["committee_index"] = str(2**64 - 1)
    out_of_range = consensus.api_ssz("minimal", FORKS[fork], kind, vote)
    # ATTESTATION_SUBNET_COUNT is 64.
    messages = [(0, subnet, data), (0, subnet, out_of_range), (0, (subnet + 1) % 64, data)]
    assert consensus.gossip_validation(
        name="minimal",
        fork=FORKS[fork],
        topic=meta["topic"],
        messages=messages,
        **case_store("minimal", case, meta),
    ) == [("ignore", future)] * len(messages)


@pytest.mark.parametrize("topic", ["beacon_block", "voluntary_exit"])
def test_genesis_clock_disparity(topic: str) -> None:
    handler = "gossip_beacon_block"
    case = (
        FILES / "minimal/phase0/networking" / handler / "pyspec_tests" / f"{handler}__valid_block"
    )
    meta = gossip_meta(case)
    state = consensus.api_json("minimal", "phase0", "BeaconState", read(case, "state"))
    state["genesis_time"] = "1000"
    anchor_state = consensus.api_ssz("minimal", "phase0", "BeaconState", state)
    root, _ = consensus.ssz_static("minimal", "phase0", "BeaconState", anchor_state)
    block = consensus.api_json(
        "minimal", "phase0", "SignedBeaconBlock", read(case, meta["blocks"][0]["block"])
    )
    block["message"]["state_root"] = "0x" + root.hex()
    anchor = consensus.api_ssz("minimal", "phase0", "SignedBeaconBlock", block)
    if topic == "beacon_block":
        message = anchor
        expected = [
            ("ignore", "block is from a future slot"),
            ("ignore", "block is not from a slot greater than the latest finalized slot"),
        ]
    else:
        # An exit at epoch zero with an absent validator reaches the index check at genesis.
        message = consensus.api_ssz(
            "minimal",
            "phase0",
            "SignedVoluntaryExit",
            {
                "message": {"epoch": "0", "validator_index": str(2**64 - 1)},
                "signature": "0x" + "00" * 96,
            },
        )
        expected = [
            ("ignore", "voluntary exit epoch is in the future"),
            ("reject", "validator index out of range"),
        ]
    # Genesis is at 1,000,000 ms and the maximum gossip clock disparity is 500 ms.
    # The first clock plus the disparity is 1 ms before genesis, and the second is at genesis.
    assert (
        consensus.gossip_validation(
            "minimal",
            "phase0",
            anchor_state,
            anchor,
            topic,
            [(1_000_000 - 501, 0, message), (1_000_000 - 500, 0, message)],
        )
        == expected
    )


def test_change_of_credentials_before_capella():
    case = valid_case("gossip_voluntary_exit")
    with raises(
        consensus.ForkChoiceError,
        "gossip validation of the topic bls_to_execution_change at bellatrix is not yet specified",
    ):
        consensus.gossip_validation(
            "minimal", "bellatrix", read(case, "state"), b"", "bls_to_execution_change", []
        )


def test_seen_keys_follow_valid_messages():
    # A valid exit records its validator, so the same exit is then ignored.
    case = valid_case("gossip_voluntary_exit")
    meta = gossip_meta(case)
    message = meta["messages"][0]
    data = read(case, message["message"])
    outcomes = consensus.gossip_validation(
        "minimal",
        "shapella",
        read(case, "state"),
        read(case, meta["blocks"][0]["block"]),
        "voluntary_exit",
        [(message["current_time_ms"], 0, data)] * 2,
    )
    assert outcomes == [
        ("valid", None),
        ("ignore", "already seen voluntary exit for this validator"),
    ]


def test_message_of_another_shape():
    with raises(
        consensus.ForkChoiceError,
        "a message is (time, subnet, bytes) or (time, subnet, bytes, topic)",
    ) as info:
        # A wrong type on purpose: the test asserts the runtime rejection.
        consensus.gossip_validation("minimal", "shapella", b"", b"", "voluntary_exit", [(1, 0)])  # ty: ignore[invalid-argument-type]
    assert info.value.code == 0


@pytest.mark.parametrize(
    "block", [(0, None), (0, None, b"", None, False, 0)], ids=["too short", "too long"]
)
def test_block_of_another_shape(block: tuple[object, ...]):
    with raises(
        consensus.ForkChoiceError,
        "a block is (kind, status, bytes), (kind, status, bytes, envelope) or "
        "(kind, status, bytes, envelope, late)",
    ) as info:
        consensus.gossip_validation(
            "minimal",
            "shapella",
            b"",
            b"",
            "voluntary_exit",
            [],
            # A wrong type on purpose: the test asserts the runtime rejection.
            blocks=[block],  # ty: ignore[invalid-argument-type]
        )
    assert info.value.code == 0


def test_time_out_of_range():
    message = f"expected an int below {2**64}, got {2**64}"
    with raises(consensus.ForkChoiceError, message) as info:
        consensus.gossip_validation(
            "minimal", "shapella", b"", b"", "voluntary_exit", [(2**64, 0, b"")]
        )
    assert info.value.code == 0


def test_finalized_root_length():
    with raises(consensus.ForkChoiceError, "expected 32 bytes, got 31") as info:
        consensus.gossip_validation(
            "minimal", "shapella", b"", b"", "voluntary_exit", [], finalized=(0, bytes(31))
        )
    assert info.value.code == 0


@pytest.mark.parametrize("verify", [1, None])
def test_verify_must_be_a_bool(verify):
    with raises(consensus.ForkChoiceError, "expected a bool") as info:
        consensus.gossip_validation("minimal", "shapella", b"", b"", "voluntary_exit", [], verify)
    assert info.value.code == 0


def _envelope_error(envelope: bytes | None) -> tuple[int, str]:
    # The anchor block is empty, so the run stops at its decoding, after the blocks are read.
    case = valid_case("gossip_voluntary_exit")
    try:
        consensus.gossip_validation(
            "minimal",
            "shapella",
            read(case, "state"),
            b"",
            "voluntary_exit",
            [],
            blocks=[(0, None, b"", envelope)],
        )
    except consensus.ForkChoiceError as error:
        return error.code, str(error)
    raise AssertionError("the run did not stop")


def test_none_is_no_envelope():
    # None reads as empty bytes, so both stop at the same point with the same error.
    assert _envelope_error(None) == _envelope_error(b"")


def test_meta_with_a_field_of_another_type_is_rejected(tmp_path: Path) -> None:
    # The string false is no bool, though a truth test would read it as true.
    (tmp_path / "meta.yaml").write_text(
        'topic: beacon_block\nmessages: []\nblocks:\n  - block: block_0\n    failed: "false"\n'
    )
    with raises(TypeError, "expected a JSON boolean, got 'false'"):
        gossip_meta(tmp_path)


# The Fulu cases of a valid block and of a valid attester slashing, on one state at genesis time 0.
_FULU = FILES / "minimal" / "fulu" / "networking"
_FULU_BLOCK = _FULU / "gossip_beacon_block" / "pyspec_tests" / "gossip_beacon_block__valid_block"
_FULU_SLASHING = (
    _FULU / "gossip_attester_slashing" / "pyspec_tests" / "gossip_attester_slashing__valid"
)


def _disabled_from(case: Path, epoch: int, verify: bool = True) -> CaseStore:
    """The store of a Fulu case, with `ATTESTER_SLASHINGS_DISABLED_EPOCH` at `epoch`."""
    store = case_store("minimal", case, gossip_meta(case))
    epochs = replacements({"ATTESTER_SLASHINGS_DISABLED_EPOCH": epoch}, "minimal")
    return {**store, "config": {**(store["config"] or {}), **epochs}, "verify": verify}


@pytest.mark.parametrize(
    "epoch, outcome",
    [(2, ("valid", None)), (1, ("ignore", "attester slashings are disabled"))],
)
def test_attester_slashing_topic_at_fulu_boundary(epoch: int, outcome: tuple[str, str | None]):
    # The clock reads slot 8, the first slot of epoch 1, so epoch 2 is still in the future.
    meta = gossip_meta(_FULU_SLASHING)
    message = (8 * 6000, 0, read(_FULU_SLASHING, meta["messages"][0]["message"]))
    assert consensus.gossip_validation(
        name="minimal",
        fork=FORKS["fulu"],
        topic=meta["topic"],
        messages=[message],
        **_disabled_from(_FULU_SLASHING, epoch),
    ) == [outcome]


@pytest.mark.parametrize(
    "epoch, outcome",
    [(1, ("valid", None)), (0, ("reject", "block contains attester slashings"))],
)
def test_block_topic_at_fulu_boundary(epoch: int, outcome: tuple[str, str | None]):
    # The block of slot 1, in epoch 0, carries the valid attester slashing of the other case.
    meta = gossip_meta(_FULU_BLOCK)
    first = meta["messages"][0]
    signed = consensus.api_json(
        "minimal", FORKS["fulu"], "SignedBeaconBlock", read(_FULU_BLOCK, first["message"])
    )
    assert signed["message"]["slot"] == "1"
    slashing = consensus.api_json(
        "minimal",
        FORKS["fulu"],
        "AttesterSlashing",
        read(_FULU_SLASHING, gossip_meta(_FULU_SLASHING)["messages"][0]["message"]),
    )
    signed["message"]["body"]["attester_slashings"] = [slashing]
    block = consensus.api_ssz("minimal", FORKS["fulu"], "SignedBeaconBlock", signed)
    # The new body breaks the signature of the proposer, so the store checks no signature.
    assert consensus.gossip_validation(
        name="minimal",
        fork=FORKS["fulu"],
        topic=meta["topic"],
        messages=[(first["current_time_ms"], 0, block)],
        **_disabled_from(_FULU_BLOCK, epoch, verify=False),
    ) == [outcome]


def test_bid_parent_payload_comes_from_the_store() -> None:
    # The vendored valid case, with the payload of the head block left out of the store.
    # Its envelope still passes on its topic, but a valid envelope no longer marks its payload.
    # Only a payload that the store has verified counts, as consensus-specs PR 6103 specifies.
    case = (
        FILES
        / "minimal"
        / "gloas"
        / "networking"
        / "gossip_execution_payload_bid"
        / "pyspec_tests"
        / "gossip_execution_payload_bid__valid"
    )
    meta = gossip_meta(case)
    envelope = meta["blocks"][-1].pop("payload")
    preferences, bid = meta["messages"]
    # Send the envelope on gossip alone, between the two messages of the case.
    messages = [
        (
            preferences["current_time_ms"],
            0,
            read(case, preferences["message"]),
            "proposer_preferences",
        ),
        (0, 0, read(case, envelope), "execution_payload"),
        (bid["current_time_ms"], 0, read(case, bid["message"]), meta["topic"]),
    ]
    assert consensus.gossip_validation(
        name="minimal",
        fork=FORKS["gloas"],
        topic=meta["topic"],
        messages=messages,
        **case_store("minimal", case, meta),
    ) == [
        ("valid", None),
        ("valid", None),
        ("ignore", "bid's parent block hash is not a verified execution payload"),
    ]
