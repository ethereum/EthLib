"""The Beacon API pool endpoints of EthLib against the gossip validation vectors."""

import hashlib
import struct
from pathlib import Path
from typing import Any

import pytest
from py_ecc.bls import G2ProofOfPossession

from ethlib import consensus
from raising import raises

from .containers import FORKS
from .test_beacon_api_events import parsed
from .test_gossip_validation import (
    FILES,
    MESSAGE_TOPICS,
    GossipMeta,
    case_store,
    gossip_meta,
    read,
    valid_case,
)
from .test_honest_validator import (
    DOMAIN_PROPOSER_PREFERENCES,
    GAS_LIMIT,
    GLOAS_FORK_VERSION,
    SLOTS_PER_EPOCH,
    altair_state,
)

# The pool endpoint of each gossip handler whose objects a client may submit.
ENDPOINTS = {
    "gossip_attester_slashing": "attester_slashings",
    "gossip_proposer_slashing": "proposer_slashings",
    "gossip_voluntary_exit": "voluntary_exits",
    "gossip_bls_to_execution_change": "bls_to_execution_changes",
    "gossip_beacon_attestation": "attestations",
    "gossip_beacon_aggregate_and_proof": "aggregate_and_proofs",
    "gossip_sync_committee_message": "sync_committees",
    "gossip_sync_committee_contribution_and_proof": "contribution_and_proofs",
    "gossip_payload_attestation_message": "payload_attestations",
    "gossip_proposer_preferences": "proposer_preferences",
    "gossip_execution_payload_bid": "execution_payload_bids",
}

# The event and the type of the object of each handler whose objects give an event.
EVENTS = {
    "gossip_attester_slashing": ("attester_slashing", "AttesterSlashing"),
    "gossip_proposer_slashing": ("proposer_slashing", "ProposerSlashing"),
    "gossip_voluntary_exit": ("voluntary_exit", "SignedVoluntaryExit"),
    "gossip_bls_to_execution_change": ("bls_to_execution_change", "SignedBLSToExecutionChange"),
    "gossip_sync_committee_contribution_and_proof": (
        "contribution_and_proof",
        "SignedContributionAndProof",
    ),
    "gossip_payload_attestation_message": (
        "payload_attestation_message",
        "PayloadAttestationMessage",
    ),
    "gossip_proposer_preferences": ("proposer_preferences", "SignedProposerPreferences"),
    "gossip_execution_payload_bid": ("execution_payload_bid", "SignedExecutionPayloadBid"),
}

# The events whose data holds the object under the consensus version of its fork.
VERSIONED = {"payload_attestation_message", "proposer_preferences", "execution_payload_bid"}

# The forks before Electra, whose attestation subnets carry attestations.
EARLY = {"phase0", "altair", "bellatrix", "capella", "deneb"}

# The reasons of gossip for a message on a subnet other than its own.
# The node picks the subnet of a submitted object itself, so these cases do not apply.
WRONG_SUBNET = {"attestation is for wrong subnet", "subnet_id is not valid for the validator"}


def _submits(meta: GossipMeta) -> bool:
    """Whether a case sends only objects of its own topic, and expects no wrong subnet."""
    # Cases that mix topics run in the publish suite, which sends each message to its own endpoint.
    return all(
        message.get("reason") not in WRONG_SUBNET
        and MESSAGE_TOPICS.get(message["message"].rsplit("_0x", 1)[0], meta["topic"])
        == meta["topic"]
        for message in meta["messages"]
    )


def _vendored_cases() -> list[tuple[str, str, Path]]:
    """Every vendored case of a handler with a pool endpoint, as its preset, fork and directory."""
    cases = []
    for meta_file in sorted(FILES.rglob("meta.yaml")):
        case = meta_file.parent
        preset, fork, _, handler = case.relative_to(FILES).parts[:4]
        if handler in ENDPOINTS and _submits(gossip_meta(case)):
            cases.append((preset, fork, case))
    return cases


def _cases() -> list[pytest.ParameterSet]:
    """Every vendored case of a handler with a pool endpoint, as a parameter of a test."""
    return [
        pytest.param(preset, fork, case, id=case.relative_to(FILES).as_posix())
        for preset, fork, case in _vendored_cases()
    ]


def event(preset: str, fork: str, handler: str, data: bytes) -> list[tuple[str, dict[str, Any]]]:
    """The events of an object that passes gossip, or none for a topic without an event."""
    if handler == "gossip_beacon_attestation":
        name, type_name = (
            ("attestation", "Attestation")
            if fork in EARLY
            else ("single_attestation", "SingleAttestation")
        )
    elif handler in EVENTS:
        name, type_name = EVENTS[handler]
    else:
        return []
    obj = consensus.api_json(preset, FORKS[fork], type_name, data)
    if name in VERSIONED:
        obj = {"version": fork, "data": obj}
    return [(name, obj)]


def test_every_endpoint_has_cases() -> None:
    """Each pool endpoint is exercised by a vendored gossip case."""
    handlers: set[str] = {case.parts[-3] for _, _, case in _vendored_cases()}
    assert handlers == set(ENDPOINTS)


@pytest.mark.parametrize("preset, fork, case", _cases())
def test_case(preset: str, fork: str, case: Path) -> None:
    """Each object of a case, in its own request in turn, fails exactly when gossip refuses it."""
    meta = gossip_meta(case)
    endpoint = ENDPOINTS[case.parts[-3]]
    requests = [
        (message.get("current_time_ms", 0), endpoint, [read(case, message["message"])])
        for message in meta["messages"]
    ]
    answers = parsed(
        consensus.api_post(
            name=preset, fork=FORKS[fork], requests=requests, **case_store(preset, case, meta)
        )
    )
    handler = case.parts[-3]
    expected = [
        (200, [], event(preset, fork, handler, item[0]))
        if message["expected"] == "valid"
        else (400, [(0, message["reason"])], [])
        for message, (_, _, item) in zip(meta["messages"], requests, strict=True)
    ]
    assert answers == expected


def test_list_reports_each_failure() -> None:
    """A list of three copies of one change fails at positions 1 and 2, and the first passes."""
    case = valid_case("gossip_bls_to_execution_change")
    meta = gossip_meta(case)
    message = meta["messages"][0]
    change = read(case, message["message"])
    answers = parsed(
        consensus.api_post(
            name="minimal",
            fork=FORKS["capella"],
            requests=[
                (message.get("current_time_ms", 0), "bls_to_execution_changes", [change] * 3)
            ],
            **case_store("minimal", case, meta),
        )
    )
    reason = "already seen BLS to execution change for this validator"
    events = event("minimal", "capella", "gossip_bls_to_execution_change", change)
    assert answers == [(400, [(1, reason), (2, reason)], events)]


def test_far_future_attestation() -> None:
    """An attestation 2^63 slots ahead fails on the clock, before the node advances any state."""
    handler = "gossip_beacon_attestation"
    case = (
        FILES / "minimal" / "deneb" / "networking" / handler / "pyspec_tests" / f"{handler}__valid"
    )
    meta = gossip_meta(case)
    message = meta["messages"][0]
    vote = consensus.api_json(
        "minimal", FORKS["deneb"], "Attestation", read(case, message["message"])
    )
    vote["data"]["slot"] = str(2**63)
    vote["data"]["target"]["epoch"] = str(2**63 // 8)  # SLOTS_PER_EPOCH on minimal.
    item = consensus.api_ssz("minimal", FORKS["deneb"], "Attestation", vote)
    answers = parsed(
        consensus.api_post(
            name="minimal",
            fork=FORKS["deneb"],
            requests=[(message.get("current_time_ms", 0), "attestations", [item])],
            **case_store("minimal", case, meta),
        )
    )
    assert answers == [(400, [(0, "attestation slot is from a future slot")], [])]


def test_list_events_follow_positions() -> None:
    """In a list whose first item fails and second passes, only the second gives its event."""
    case = valid_case("gossip_bls_to_execution_change")
    meta = gossip_meta(case)
    message = meta["messages"][0]
    change = read(case, message["message"])
    # The message starts with the validator index, which no validator of the state holds here.
    unknown = (2**40).to_bytes(8, "little") + change[8:]
    answers = parsed(
        consensus.api_post(
            name="minimal",
            fork=FORKS["capella"],
            requests=[
                (message.get("current_time_ms", 0), "bls_to_execution_changes", [unknown, change])
            ],
            **case_store("minimal", case, meta),
        )
    )
    [(status, failures, events)] = answers
    assert (status, [position for position, _ in failures]) == (400, [0])
    assert events == event("minimal", "capella", "gossip_bls_to_execution_change", change)


@pytest.mark.parametrize("count", [0, 2])
@pytest.mark.parametrize(
    "endpoint, message",
    [
        ("attester_slashings", "the attester slashing endpoint takes one slashing"),
        ("proposer_slashings", "the proposer slashing endpoint takes one slashing"),
        ("voluntary_exits", "the voluntary exit endpoint takes one exit"),
    ],
)
def test_one_object_per_request(endpoint: str, message: str, count: int) -> None:
    """The endpoints of slashings and of exits take exactly one object."""
    case = valid_case("gossip_voluntary_exit")
    meta = gossip_meta(case)
    with raises(consensus.ForkChoiceError, message) as info:
        consensus.api_post(
            name="minimal",
            fork=FORKS["capella"],
            requests=[(0, endpoint, [b""] * count)],
            **case_store("minimal", case, meta),
        )
    assert info.value.code == 0


@pytest.mark.parametrize(
    "endpoint, items, message",
    [
        ("deposits", [], "the pool endpoint deposits is not specified"),
        ("sync_committees", [], "the sync committee endpoints serve only from Altair"),
        ("contribution_and_proofs", [], "the sync committee endpoints serve only from Altair"),
        (
            "bls_to_execution_changes",
            [],
            "the endpoint of changes of BLS credentials serves only from Capella",
        ),
        ("payload_attestations", [], "the payload attestation endpoint serves only from Gloas"),
        (
            "proposer_preferences",
            [],
            "the proposer preferences endpoint needs a Fulu or later store",
        ),
        ("execution_payload_bids", [], "the bid endpoint serves only from Gloas"),
    ],
)
def test_endpoint_refused(endpoint: str, items: list[bytes], message: str) -> None:
    """An endpoint that the fork does not serve fails with code 0, after the store is built."""
    case = FILES / "minimal" / "phase0" / "networking" / "gossip_voluntary_exit" / "pyspec_tests"
    case /= "gossip_voluntary_exit__valid"
    meta = gossip_meta(case)
    with raises(consensus.ForkChoiceError, message) as info:
        consensus.api_post(
            name="minimal",
            fork=FORKS["phase0"],
            requests=[(0, endpoint, items)],
            **case_store("minimal", case, meta),
        )
    assert info.value.code == 0


def test_one_bid_per_request() -> None:
    """The bid endpoint takes exactly one bid."""
    case = FILES / "minimal" / "gloas" / "networking" / "gossip_execution_payload_bid"
    case = next(path.parent for path in sorted(case.rglob("meta.yaml")))
    meta = gossip_meta(case)
    with raises(consensus.ForkChoiceError, "the bid endpoint takes one bid") as info:
        consensus.api_post(
            name="minimal",
            fork=FORKS["gloas"],
            requests=[(0, "execution_payload_bids", [])],
            **case_store("minimal", case, meta),
        )
    assert info.value.code == 0


# Mainnet at consensus-specs 6d0669e6a6c7a5b985a95e518f4e991a412422cd, configs/mainnet.yaml.
# The Gloas gossip vectors use Gloas objects even for the dependent block before the fork.
# Build a Fulu anchor instead, with one active validator, the proposer at every slot (EIP-7917).
_FIRST_GLOAS = 505600 * SLOTS_PER_EPOCH
_LOOKAHEAD_START = _FIRST_GLOAS - SLOTS_PER_EPOCH
_FULU_VERSION = bytes([6, 0, 0, 0])


def _fulu_anchor() -> tuple[bytes, bytes, bytes]:
    """A Fulu checkpoint at the start of epoch 505598 with no later blocks."""
    state = altair_state(1, slot=411392 * SLOTS_PER_EPOCH)
    for fork in ("bellatrix", "shapella", "dencun", "pectra", "fusaka"):
        state = consensus.upgrade_state("mainnet", fork, state)
    # The first block of epoch 505598 is also the last at or before the dependent slot.
    slot = struct.pack("<Q", _LOOKAHEAD_START - SLOTS_PER_EPOCH)
    state = state[:40] + slot + state[48:]
    # Use the empty block with this state root. Its message follows the offset and signature.
    anchor = consensus.genesis_block("mainnet", "fusaka", state)
    block = slot + anchor[108:]
    root, _ = consensus.ssz_static("mainnet", "fusaka", "BeaconBlock", block)
    return state, anchor[:100] + block, root


def _signed_preferences(root: bytes, slot: int, version: bytes) -> bytes:
    """Sign the EIP-7732 preferences with validator 0's key and the given fork version."""
    message = root + struct.pack("<QQ", slot, 0) + bytes([5]) * 20 + struct.pack("<Q", GAS_LIMIT)
    object_root, _ = consensus.ssz_static("mainnet", "glamsterdam", "ProposerPreferences", message)
    # The genesis validators root of this state is zero.
    fork_data = hashlib.sha256(version + bytes(28) + bytes(32)).digest()
    domain = DOMAIN_PROPOSER_PREFERENCES + fork_data[:28]
    return message + G2ProofOfPossession.Sign(1, hashlib.sha256(object_root + domain).digest())


def test_first_gloas_preferences_from_fulu() -> None:
    """Gossip and submission check the proposal domain and keep only the first valid message."""
    state, anchor, root = _fulu_anchor()
    now = _LOOKAHEAD_START * 12000
    topic = "proposer_preferences"
    early = _signed_preferences(root, _FIRST_GLOAS - 1, _FULU_VERSION)
    wrong = _signed_preferences(root, _FIRST_GLOAS, _FULU_VERSION)
    valid = _signed_preferences(root, _FIRST_GLOAS, GLOAS_FORK_VERSION)
    # A different dependent root misses the cache, as does the next slot at the same root.
    unknown = _signed_preferences(bytes(32), _FIRST_GLOAS, GLOAS_FORK_VERSION)
    following = _signed_preferences(root, _FIRST_GLOAS + 1, GLOAS_FORK_VERSION)
    # A clock past the fork: Fulu computes the lookahead of the second Gloas epoch, not the third.
    later = (_FIRST_GLOAS + SLOTS_PER_EPOCH) * 12000
    second = _signed_preferences(root, _FIRST_GLOAS + SLOTS_PER_EPOCH, GLOAS_FORK_VERSION)
    third = _signed_preferences(root, _FIRST_GLOAS + 2 * SLOTS_PER_EPOCH, GLOAS_FORK_VERSION)
    duplicate = "already seen preferences for this dependent root and proposal slot"
    # Gloas P2P, proposer_preferences. A repeated key takes priority over a bad signature.
    assert consensus.gossip_validation(
        "mainnet",
        "fusaka",
        state,
        anchor,
        topic,
        [
            (now - 12000, 0, valid),
            (now, 0, early),
            (now, 0, wrong),
            (now, 0, valid),
            (now, 0, wrong),
            (now, 0, unknown),
            (now, 0, following),
            (later, 0, second),
            (later, 0, third),
        ],
    ) == [
        ("ignore", "proposer for the proposal slot is not yet known"),
        ("ignore", "proposal epoch is pre-gloas"),
        ("reject", "invalid proposer preferences signature"),
        ("valid", None),
        ("ignore", duplicate),
        ("ignore", "dependent block has not been seen"),
        ("valid", None),
        ("valid", None),
        ("ignore", "proposal epoch needs a gloas state"),
    ]
    # Beacon APIs v5.0.0, validator/proposer_preferences and eventstream.
    answers = consensus.api_post(
        "mainnet",
        "fusaka",
        state,
        anchor,
        [(now, topic, [item]) for item in (early, wrong, valid, wrong)],
    )
    assert parsed(answers) == [
        (400, [(0, "proposal epoch is pre-gloas")], []),
        (400, [(0, "invalid proposer preferences signature")], []),
        (200, [], event("mainnet", "gloas", "gossip_proposer_preferences", valid)),
        (400, [(0, duplicate)], []),
    ]
