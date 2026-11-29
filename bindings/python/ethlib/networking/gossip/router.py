"""The gossipsub router: a received RPC, membership, publishing and the heartbeat."""

from collections.abc import Mapping, Sequence
from dataclasses import asdict, dataclass
from typing import Any, Literal, TypeAlias

# Every domain links into one extension module.
# That module lives in the `cryptography` package.
from ethlib.cryptography import _native
from ethlib.errors import GossipError as GossipError

# The converters of the RPC module are private to the package, which this module is part of.
from ethlib.networking.gossip.rpc import Control, Message, Rpc, _control, _message

# A validation result: accepted, or ignored or rejected with a reason.
# The package supports Python 3.10, which has no `type` statement.
ValidationResult: TypeAlias = Literal["accept"] | tuple[Literal["ignore", "reject"], str]


@dataclass(frozen=True, slots=True, kw_only=True)
class GossipsubParameters:
    """The gossipsub parameters of the consensus layer, with times in milliseconds or seconds."""

    d: int
    d_low: int
    d_high: int
    d_lazy: int
    heartbeat_interval_ms: int
    fanout_ttl: int
    mcache_len: int
    mcache_gossip: int
    seen_ttl: int


@dataclass(frozen=True, slots=True, kw_only=True)
class ClientChoices:
    """The values that gossipsub v1.1 leaves to the client, which the exports check."""

    # The exports reject d_out of D_low or more, or above half of D.
    # The gossip factor is a numerator and a nonzero denominator, at most 1.
    # The two backoffs are positive whole seconds below 2**64, as a PRUNE carries them.
    # The prune backoff that receive_rpc takes is in milliseconds instead.
    d_score: int
    d_out: int
    gossip_factor: tuple[int, int]
    gossip_round_up: bool
    flood_publish: bool
    prune_backoff_s: int
    unsubscribe_backoff_s: int
    # The spam limits of gossipsub v1.1, each per peer.
    # They cap the IHAVEs read and the IDs asked per heartbeat, and the answers of one message.
    max_ihave_messages: int
    max_ihave_length: int
    gossip_retransmission: int


@dataclass(frozen=True, slots=True, kw_only=True)
class Standing:
    """What the router reads of the score of a peer: below zero, and below three thresholds."""

    negative: bool = False
    below_gossip: bool = False
    below_publish: bool = False
    below_graylist: bool = False


@dataclass(frozen=True, slots=True, kw_only=True)
class RouterState:
    """The state of a router; the caches hold message IDs of 20 bytes and times in milliseconds."""

    topics: tuple[str, ...] = ()
    peer_topics: tuple[tuple[bytes, tuple[str, ...]], ...] = ()
    mesh: tuple[tuple[str, tuple[bytes, ...]], ...] = ()
    fanout: tuple[tuple[str, tuple[bytes, ...]], ...] = ()
    last_publish: tuple[tuple[str, int], ...] = ()
    backoff: tuple[tuple[tuple[str, bytes], int], ...] = ()
    outbound: tuple[bytes, ...] = ()
    explicit: tuple[bytes, ...] = ()
    # Each window lists its IDs, each with the newest message of that ID.
    mcache: tuple[tuple[tuple[bytes, Message], ...], ...] = ((),)
    # The router returns the seen cache in the order of the IDs, one entry per ID.
    seen: tuple[tuple[bytes, int], ...] = ()
    # Per peer: the IHAVEs it sent and the IDs asked of it since the heartbeat.
    ihaves: tuple[tuple[bytes, int], ...] = ()
    requested: tuple[tuple[bytes, int], ...] = ()
    # Per peer and message ID: the answers to its IWANTs.
    answered: tuple[tuple[tuple[bytes, bytes], int], ...] = ()


@dataclass(frozen=True, slots=True, kw_only=True)
class Out:
    """What the router sends and delivers on one step, each list in the order it was produced."""

    forward: tuple[tuple[bytes, Message], ...] = ()
    answers: tuple[tuple[bytes, Message], ...] = ()
    control: tuple[tuple[bytes, Control], ...] = ()
    delivered: tuple[Message, ...] = ()


# The native keys of the four mesh degrees: the Lean fields D to D_lazy in snake case.
_DEGREE_KEYS = {"d": "_d", "d_low": "_d_low", "d_high": "_d_high", "d_lazy": "_d_lazy"}

# The native keys of the two IHAVE limits: the Lean fields maxIHaveMessages and maxIHaveLength.
_LIMIT_KEYS = {
    "max_ihave_messages": "max_i_have_messages",
    "max_ihave_length": "max_i_have_length",
}


def parameters(slot_duration_ms: int, slots_per_epoch: int) -> GossipsubParameters:
    """The gossipsub parameters, given the slot duration in milliseconds and the slots per epoch."""
    value = _native.gossip_parameters(slot_duration_ms, slots_per_epoch)
    for name, key in _DEGREE_KEYS.items():
        value[name] = value.pop(key)
    return GossipsubParameters(**value)


def _params_value(params: GossipsubParameters) -> dict[str, int]:
    value = asdict(params)
    for name, key in _DEGREE_KEYS.items():
        value[key] = value.pop(name)
    return value


def _choices_value(choices: ClientChoices) -> dict[str, Any]:
    value = asdict(choices)
    for name, key in _LIMIT_KEYS.items():
        value[key] = value.pop(name)
    return value


def _mcache_value(windows: list[list[tuple[bytes, dict[str, Any]]]]) -> dict[str, Any]:
    # The native cache numbers its windows: the current one is the count of shifts so far.
    # A state from Python starts that count at the number of windows, so each window has a number.
    # Each ID keeps its newest message, from the newest window that lists it.
    shifts = len(windows)
    messages: dict[bytes, tuple[dict[str, Any], int]] = {}
    for age, window in enumerate(windows):
        for id_, message in window:
            messages.setdefault(id_, (message, shifts - age))
    return {
        "windows": [[(id_, message["topic"]) for id_, message in window] for window in windows],
        "shifts": shifts,
        "messages": [(id_, message, number) for id_, (message, number) in messages.items()],
    }


def _seen_value(seen: list[tuple[bytes, int]]) -> dict[str, Any]:
    # The native cache keeps the latest time of each ID.
    times: dict[bytes, int] = {}
    for id_, time in seen:
        times[id_] = max(times.get(id_, time), time)
    return {"times": list(times.items())}


def _state_value(state: RouterState) -> dict[str, Any]:
    # The native dict keys are the Lean field names in snake case.
    # The two caches are structures there, keyed by message ID.
    # The three counts are fields of one structure there.
    value = asdict(state)
    value["mcache"] = _mcache_value(value["mcache"])
    value["seen"] = _seen_value(value["seen"])
    value["counts"] = {key: value.pop(key) for key in ("ihaves", "requested", "answered")}
    return value


def _mcache(value: dict[str, Any]) -> tuple[tuple[tuple[bytes, Message], ...], ...]:
    # Each window lists its IDs with the newest message of each.
    messages = {id_: _message(message) for id_, message, _ in value["messages"]}
    return tuple(
        tuple((id_, messages[id_]) for id_, _ in window if id_ in messages)
        for window in value["windows"]
    )


def _state(value: dict[str, Any]) -> RouterState:
    return RouterState(
        topics=tuple(value["topics"]),
        peer_topics=tuple((peer, tuple(topics)) for peer, topics in value["peer_topics"]),
        mesh=tuple((topic, tuple(peers)) for topic, peers in value["mesh"]),
        fanout=tuple((topic, tuple(peers)) for topic, peers in value["fanout"]),
        last_publish=tuple((topic, time) for topic, time in value["last_publish"]),
        backoff=tuple(((topic, peer), end) for (topic, peer), end in value["backoff"]),
        outbound=tuple(value["outbound"]),
        explicit=tuple(value["explicit"]),
        mcache=_mcache(value["mcache"]),
        seen=tuple((id_, time) for id_, time in value["seen"]["times"]),
        ihaves=tuple((peer, n) for peer, n in value["counts"]["ihaves"]),
        requested=tuple((peer, n) for peer, n in value["counts"]["requested"]),
        answered=tuple(((peer, id_), n) for (peer, id_), n in value["counts"]["answered"]),
    )


def _standing_value(standing: Mapping[bytes, Standing]) -> list[tuple[bytes, dict[str, bool]]]:
    return [(peer, asdict(s)) for peer, s in standing.items()]


def _out(value: dict[str, Any]) -> Out:
    return Out(
        forward=tuple((peer, _message(m)) for peer, m in value["forward"]),
        answers=tuple((peer, _message(m)) for peer, m in value["answers"]),
        control=tuple((peer, _control(c)) for peer, c in value["control"]),
        delivered=tuple(_message(m) for m in value["delivered"]),
    )


def receive_rpc(
    *,
    fork: str,
    max_payload_size: int,
    params: GossipsubParameters,
    choices: ClientChoices,
    backoff_ms: int,
    prune_backoff_ms: int,
    standing: Mapping[bytes, Standing],
    validation: Mapping[bytes, ValidationResult],
    now_ms: int,
    src: bytes,
    rpc: Rpc,
    state: RouterState,
) -> tuple[RouterState, Out]:
    """The state after one RPC from a peer, and what the router sends and delivers."""
    # The fork names the rule of every message ID, whatever the digest of the topic.
    # Data whose Snappy preamble declares more than the payload cap gets the ID of raw data.
    # A peer missing from the standing has every flag false.
    # A message whose ID is missing from the validation is ignored.
    new_state, out = _native.gossip_receive_rpc(
        fork,
        max_payload_size,
        _params_value(params),
        _choices_value(choices),
        backoff_ms,
        prune_backoff_ms,
        _standing_value(standing),
        list(validation.items()),
        now_ms,
        src,
        asdict(rpc),
        _state_value(state),
    )
    return _state(new_state), _out(out)


# The exports below choose among candidate peers by taking the first ones, in candidate order.


def join(
    *,
    params: GossipsubParameters,
    standing: Mapping[bytes, Standing],
    now_ms: int,
    topic: str,
    state: RouterState,
) -> tuple[RouterState, Out]:
    """The state after this node joins a topic, and the GRAFTs it sends."""
    new_state, out = _native.gossip_join(
        _params_value(params), _standing_value(standing), now_ms, topic, _state_value(state)
    )
    return _state(new_state), _out(out)


def leave(
    *,
    params: GossipsubParameters,
    choices: ClientChoices,
    now_ms: int,
    topic: str,
    state: RouterState,
) -> tuple[RouterState, Out]:
    """The state after this node leaves a topic, and the PRUNEs it sends."""
    # The parameters serve only to check the client choices.
    new_state, out = _native.gossip_leave(
        _params_value(params), _choices_value(choices), now_ms, topic, _state_value(state)
    )
    return _state(new_state), _out(out)


def publish(
    *,
    fork: str,
    max_payload_size: int,
    params: GossipsubParameters,
    choices: ClientChoices,
    standing: Mapping[bytes, Standing],
    now_ms: int,
    message: Message,
    state: RouterState,
) -> tuple[RouterState, Out]:
    """The state after this node publishes a message, and where the message goes."""
    # The fork names the rule of the message ID, whatever the digest of the topic.
    new_state, out = _native.gossip_publish(
        fork,
        max_payload_size,
        _params_value(params),
        _choices_value(choices),
        _standing_value(standing),
        now_ms,
        asdict(message),
        _state_value(state),
    )
    return _state(new_state), _out(out)


def heartbeat(
    *,
    params: GossipsubParameters,
    choices: ClientChoices,
    ranking: Sequence[bytes],
    standing: Mapping[bytes, Standing],
    now_ms: int,
    state: RouterState,
) -> tuple[RouterState, Out]:
    """The state after one heartbeat, and the control messages it sends."""
    # The ranking lists peers by score, the best first; a peer missing from it ranks last.
    new_state, out = _native.gossip_heartbeat(
        _params_value(params),
        _choices_value(choices),
        list(ranking),
        _standing_value(standing),
        now_ms,
        _state_value(state),
    )
    return _state(new_state), _out(out)


__all__ = [
    "ClientChoices",
    "GossipError",
    "GossipsubParameters",
    "Out",
    "RouterState",
    "Standing",
    "ValidationResult",
    "heartbeat",
    "join",
    "leave",
    "parameters",
    "publish",
    "receive_rpc",
]
