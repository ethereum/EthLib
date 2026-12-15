"""The Beacon API publish endpoints of EthLib against the gossip validation vectors."""

from pathlib import Path

import pytest

from ethlib import consensus
from raising import raises

from .containers import FORKS
from .test_beacon_api_events import block_events, envelope_events, parsed
from .test_beacon_api_pool import ENDPOINTS, event
from .test_gossip_validation import (
    FILES,
    MESSAGE_TOPICS,
    CaseStore,
    GossipMessage,
    GossipMeta,
    case_store,
    disagreement,
    gossip_input,
    gossip_meta,
    read,
    runs,
)

# The publish endpoint of each gossip topic whose objects a client may publish.
PUBLISH = {
    "beacon_block": "blocks",
    "execution_payload": "execution_payload_envelopes",
}

# The endpoint of each topic that a case of a publish or bid handler sends.
TOPIC_ENDPOINTS = {
    **PUBLISH,
    "proposer_preferences": "proposer_preferences",
    "execution_payload_bid": ENDPOINTS["gossip_execution_payload_bid"],
}

# The handlers whose cases go through the endpoints: the two publish topics and the bid topic.
# Every bid case also sends envelopes, which only the publish endpoint takes.
HANDLERS = (
    "gossip_beacon_block",
    "gossip_execution_payload_envelope",
    "gossip_execution_payload_bid",
)


def _topic(meta: GossipMeta, message: GossipMessage) -> str:
    """The topic of a message of a case, by the prefix of its file."""
    return MESSAGE_TOPICS.get(message["message"].rsplit("_0x", 1)[0], meta["topic"])


def _vendored_cases() -> list[tuple[str, str, Path]]:
    """Every vendored case of a handler above whose messages all have an endpoint."""
    cases = []
    for meta_file in sorted(FILES.rglob("meta.yaml")):
        case = meta_file.parent
        preset, fork, _, handler = case.relative_to(FILES).parts[:4]
        if handler not in HANDLERS or not runs(fork, handler):
            continue
        meta = gossip_meta(case)
        if all(_topic(meta, message) in TOPIC_ENDPOINTS for message in meta["messages"]):
            cases.append((preset, fork, case))
    return cases


def _cases() -> list[pytest.ParameterSet]:
    """The vendored cases of the handlers above, as parameters of a test."""
    params = []
    for preset, fork, case in _vendored_cases():
        path = case.relative_to(FILES).as_posix()
        params.append(pytest.param(preset, fork, case, id=path, marks=disagreement(path)))
    return params


def test_every_handler_has_cases() -> None:
    """Each handler above, so each publish endpoint and the bid endpoint, has a vendored case."""
    handlers: set[str] = {case.parts[-3] for _, _, case in _vendored_cases()}
    assert handlers == set(HANDLERS)


@pytest.mark.parametrize("preset, fork, case", _cases())
def test_case(preset: str, fork: str, case: Path) -> None:
    """Each object of a case, sent in turn to its endpoint, is refused exactly when gossip is."""
    meta = gossip_meta(case)
    requests = []
    for message in meta["messages"]:
        endpoint = TOPIC_ENDPOINTS[_topic(meta, message)]
        item = [read(case, message["message"])]
        time = message.get("current_time_ms", 0)
        # The publish endpoints take the gossip level; the pool endpoints take no level.
        level = "gossip" if endpoint in PUBLISH.values() else None
        requests.append((time, endpoint, item, level))
    store = case_store(preset, fork, case, meta)
    with gossip_input(
        len(requests),
        lambda: consensus.api_post(name=preset, fork=FORKS[fork], requests=[], **store),
    ):
        responses = consensus.api_post(name=preset, fork=FORKS[fork], requests=requests, **store)
    answers = parsed(responses)
    for message, request, answer in zip(meta["messages"], requests, answers, strict=True):
        status, failures, events = answer
        topic, item = _topic(meta, message), request[2][0]
        if message["expected"] != "valid":
            # An object that fails gossip gives no event.
            assert answer == (400, [(0, message["reason"])], [])
        elif TOPIC_ENDPOINTS[topic] not in PUBLISH.values():
            assert answer == (200, [], event(preset, fork, f"gossip_{topic}", item))
        else:
            # A valid object passes; whether the node then integrates it is not in the case.
            # It is broadcast but not integrated within the clock disparity, for example.
            assert failures == []
            assert status in {200, 202}
            gossip, imported = (
                block_events(fork, item, imported=True)
                if topic == "beacon_block"
                else envelope_events(fork, item)
            )
            # An integrated object new to the store also gives its import event.
            assert events in ([[gossip]] if status == 202 else [[gossip], [gossip, imported]])


def _valid_block() -> tuple[int, bytes, CaseStore]:
    """The time and the bytes of the block of a valid Capella block case, and its store."""
    case = FILES / "minimal" / "capella" / "networking" / "gossip_beacon_block" / "pyspec_tests"
    case /= "gossip_beacon_block__valid_block"
    meta = gossip_meta(case)
    message = meta["messages"][0]
    return (
        message.get("current_time_ms", 0),
        read(case, message["message"]),
        case_store("minimal", "capella", case, meta),
    )


@pytest.mark.parametrize("level", ["gossip", "consensus", "consensus_and_equivocation", None])
def test_valid_block_is_integrated(level: str | None) -> None:
    """A valid block passes every level, joins the store, and a second copy is refused."""
    time, block, store = _valid_block()
    answers = consensus.api_post(
        name="minimal",
        fork=FORKS["capella"],
        requests=[(time, "blocks", [block], level), (time, "blocks", [block], level)],
        **store,
    )
    reason = "block is not the first valid block for this slot and proposer"
    assert [(status, failures) for status, failures, _ in answers] == [
        (200, []),
        (400, [(0, reason)]),
    ]
    # The integrated block gives its gossip and block events, and the refused copy none.
    assert [[topic for topic, _ in events] for _, _, events in answers] == [
        ["block_gossip", "block"],
        [],
    ]


def test_consensus_level_refuses_a_bad_state_root() -> None:
    """A block with a wrong state root passes gossip, but not the consensus level."""
    time, block, store = _valid_block()
    # The signed block is an offset and a signature, then the message.
    # The message starts with the slot, the proposer, the parent root and the state root.
    # The signatures are not checked here, so a changed state root passes gossip.
    offset = 4 + 96 + 8 + 8 + 32
    tampered = block[:offset] + bytes(32) + block[offset + 32 :]
    store["verify"] = False
    answers = consensus.api_post(
        name="minimal",
        fork=FORKS["capella"],
        requests=[
            (time, "blocks", [tampered], "consensus"),
            (time, "blocks", [tampered], "consensus_and_equivocation"),
            (time, "blocks", [tampered], None),
            (time, "blocks", [tampered], "gossip"),
        ],
        **store,
    )
    reason = "consensus: the fork choice rejects it"
    # A refused block is not seen, so the default level broadcasts it.
    # The gossip level then finds it already seen.
    seen = "block is not the first valid block for this slot and proposer"
    assert [(status, failures) for status, failures, _ in answers] == [
        (400, [(0, reason)]),
        (400, [(0, reason)]),
        (202, []),
        (400, [(0, seen)]),
    ]
    # A block that passes gossip gives its gossip event, even when its level refuses it.
    assert [[topic for topic, _ in events] for _, _, events in answers] == [
        ["block_gossip"],
        ["block_gossip"],
        ["block_gossip"],
        [],
    ]


@pytest.mark.parametrize(
    "level, answer",
    [
        ("consensus", (200, [], ["block_gossip", "block"])),
        (
            "consensus_and_equivocation",
            (400, [(0, "equivocation: the block has a rival")], ["block_gossip"]),
        ),
    ],
)
def test_equivocation_level_refuses_a_rival(
    level: str, answer: tuple[int, list[tuple[int, str]], list[str]]
) -> None:
    """A valid block with a rival in the store passes the consensus level, but not the highest."""
    time, block, store = _valid_block()
    # The rival has the slot and the proposer of the block, but a parent that the store lacks.
    # The store holds it as a block that failed validation, so gossip never saw it.
    # With no known parent it stays out of the tree of the fork choice.
    offset = 4 + 96 + 8 + 8
    rival = block[:offset] + b"\xff" * 32 + block[offset + 32 :]
    store["verify"] = False
    store["blocks"] = [*store["blocks"], (1, None, rival, b"", False)]
    answers = consensus.api_post(
        name="minimal", fork=FORKS["capella"], requests=[(time, "blocks", [block], level)], **store
    )
    assert [
        (status, failures, [topic for topic, _ in events]) for status, failures, events in answers
    ] == [answer]


@pytest.mark.parametrize("level", ["gossip", "consensus", "consensus_and_equivocation"])
def test_valid_envelope_is_integrated(level: str) -> None:
    """A valid Gloas envelope passes every level and is integrated, and a second copy is refused."""
    case = FILES / "minimal" / "gloas" / "networking" / "gossip_execution_payload_envelope"
    case /= "pyspec_tests/gossip_execution_payload_envelope__valid"
    meta = gossip_meta(case)
    envelope = read(case, meta["messages"][0]["message"])
    request = (0, "execution_payload_envelopes", [envelope], level)
    answers = consensus.api_post(
        name="minimal",
        fork=FORKS["gloas"],
        requests=[request, request],
        **case_store("minimal", "gloas", case, meta),
    )
    reason = "already seen envelope for this block root from this builder"
    assert [(status, failures) for status, failures, _ in answers] == [
        (200, []),
        (400, [(0, reason)]),
    ]
    assert [[topic for topic, _ in events] for _, _, events in answers] == [
        ["execution_payload_gossip", "execution_payload"],
        [],
    ]


@pytest.mark.parametrize(
    "request_, message",
    [
        ((0, "blocks", [], None), "the block endpoint takes one block"),
        ((0, "blocks", [b"", b""], None), "the block endpoint takes one block"),
        (
            (0, "execution_payload_envelopes", [], None),
            "the envelope endpoint serves only from Gloas",
        ),
        ((0, "blocks", [b""], "full"), "the broadcast validation full is not specified"),
        ((0, "voluntary_exits", [b""], "gossip"), "a pool endpoint takes no broadcast validation"),
    ],
)
def test_request_refused(request_: consensus.PostRequest, message: str) -> None:
    """A request that the export cannot read fails with code 0."""
    _, _, store = _valid_block()
    with raises(consensus.ForkChoiceError, message) as info:
        consensus.api_post(name="minimal", fork=FORKS["capella"], requests=[request_], **store)
    assert info.value.code == 0


@pytest.mark.parametrize("too_short", [True, False], ids=["too short", "too long"])
def test_request_field_count(too_short: bool) -> None:
    """A request must have three fields, or four if it includes the level of checks."""
    time, block, store = _valid_block()
    request = (time, "blocks") if too_short else (time, "blocks", [block], None, "extra")
    with raises(consensus.ForkChoiceError, "a request is (time, endpoint, items, level)") as info:
        consensus.api_post(
            name="minimal",
            fork=FORKS["capella"],
            # The wrong tuple length tests the rejection at runtime.
            requests=[request],  # ty: ignore[invalid-argument-type]
            **store,
        )
    assert info.value.code == 0
