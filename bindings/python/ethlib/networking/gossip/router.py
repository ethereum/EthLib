"""The gossipsub router: a received RPC, membership, publishing, the heartbeat and disconnection."""

from collections.abc import Mapping, Sequence
from dataclasses import dataclass

# Every domain links into one extension module.
# That module lives in the `cryptography` package.
from ethlib.cryptography import _native
from ethlib.errors import GossipError
from ethlib.networking.gossip._types import (
    ClientChoicesValue,
    GossipsubParametersValue,
    MessageCacheValue,
    OutValue,
    RouterStateValue,
    ScoreEvent,
    SeenCacheValue,
    StandingValue,
    ValidationResult,
)

# The converters of the RPC module are private to the package, which this module is part of.
from ethlib.networking.gossip.rpc import (
    Control,
    ControlExtensions,
    Message,
    Rpc,
    _control,
    _extensions,
    _extensions_value,
    _message,
    _message_value,
    _rpc_value,
)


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
    """The values that gossipsub v1.1 and v1.2 leave to the client, which the exports check."""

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
    # The cap of gossipsub v1.2 on the IDONTWANTs read from a peer per heartbeat; zero ignores them.
    max_idontwant_messages: int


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
    # Per peer: the IDONTWANTs read since the heartbeat.
    idontwants: tuple[tuple[bytes, int], ...] = ()
    # Per peer: the IDs it does not want, each with the time of its last IDONTWANT for it.
    # The router returns one entry per peer, and its IDs in order, one entry per ID.
    dont_send: tuple[tuple[bytes, tuple[tuple[bytes, int], ...]], ...] = ()
    # Per peer whose first RPC arrived, graylisted or not: its extensions, or None without them.
    peer_extensions: tuple[tuple[bytes, ControlExtensions | None], ...] = ()


@dataclass(frozen=True, slots=True, kw_only=True)
class Out:
    """What the router sends and delivers on one step, each list in the order it was produced."""

    forward: tuple[tuple[bytes, Message], ...] = ()
    answers: tuple[tuple[bytes, Message], ...] = ()
    control: tuple[tuple[bytes, Control], ...] = ()
    delivered: tuple[Message, ...] = ()
    # The events of the peer score, each with the peer it concerns.
    # An event is a mesh change, a first or repeated delivery, an early GRAFT, or late extensions.
    # Late extensions are those after the first RPC, which gossipsub v1.3 forbids.
    # Their event is the bare "extensions_after_first", unlike the others, which are tuples.
    events: tuple[tuple[bytes, ScoreEvent], ...] = ()


# The native values are dicts whose keys are the Lean field names in snake case.
# The mesh degrees D to D_lazy are `_d` to `_d_lazy` there.
# The IHAVE limits are `max_i_have_messages` and `max_i_have_length` there.
# The IDONTWANT cap is `max_i_dont_want_messages` there.


def parameters(slot_duration_ms: int, slots_per_epoch: int) -> GossipsubParameters:
    """The gossipsub parameters, given the slot duration in milliseconds and the slots per epoch."""
    value = _native.gossip_parameters(slot_duration_ms, slots_per_epoch)
    return GossipsubParameters(
        d=value["_d"],
        d_low=value["_d_low"],
        d_high=value["_d_high"],
        d_lazy=value["_d_lazy"],
        heartbeat_interval_ms=value["heartbeat_interval_ms"],
        fanout_ttl=value["fanout_ttl"],
        mcache_len=value["mcache_len"],
        mcache_gossip=value["mcache_gossip"],
        seen_ttl=value["seen_ttl"],
    )


def _params_value(params: GossipsubParameters) -> GossipsubParametersValue:
    return {
        "_d": params.d,
        "_d_low": params.d_low,
        "_d_high": params.d_high,
        "_d_lazy": params.d_lazy,
        "heartbeat_interval_ms": params.heartbeat_interval_ms,
        "fanout_ttl": params.fanout_ttl,
        "mcache_len": params.mcache_len,
        "mcache_gossip": params.mcache_gossip,
        "seen_ttl": params.seen_ttl,
    }


def _choices_value(choices: ClientChoices) -> ClientChoicesValue:
    return {
        "d_score": choices.d_score,
        "d_out": choices.d_out,
        "gossip_factor": choices.gossip_factor,
        "gossip_round_up": choices.gossip_round_up,
        "flood_publish": choices.flood_publish,
        "prune_backoff_s": choices.prune_backoff_s,
        "unsubscribe_backoff_s": choices.unsubscribe_backoff_s,
        "max_i_have_messages": choices.max_ihave_messages,
        "max_i_have_length": choices.max_ihave_length,
        "gossip_retransmission": choices.gossip_retransmission,
        "max_i_dont_want_messages": choices.max_idontwant_messages,
    }


def _mcache_value(windows: tuple[tuple[tuple[bytes, Message], ...], ...]) -> MessageCacheValue:
    # The native cache numbers its windows: the current one is the count of shifts so far.
    # A state from Python starts that count at the number of windows, so each window has a number.
    # Each ID keeps its newest message, from the newest window that lists it.
    shifts = len(windows)
    messages: dict[bytes, tuple[Message, int]] = {}
    for age, window in enumerate(windows):
        for id_, message in window:
            messages.setdefault(id_, (message, shifts - age))
    return {
        "windows": [[(id_, message.topic) for id_, message in window] for window in windows],
        "shifts": shifts,
        "messages": [
            (id_, _message_value(message), number) for id_, (message, number) in messages.items()
        ],
    }


def _seen_value(seen: tuple[tuple[bytes, int], ...]) -> SeenCacheValue:
    # The native cache keeps the latest time of each ID.
    times: dict[bytes, int] = {}
    for id_, time in seen:
        times[id_] = max(times.get(id_, time), time)
    return {"times": list(times.items())}


def _dont_send_value(
    dont_send: tuple[tuple[bytes, tuple[tuple[bytes, int], ...]], ...],
) -> list[tuple[bytes, SeenCacheValue]]:
    # The native router reads the first entry of a peer, so the entries of one peer merge here.
    ids: dict[bytes, list[tuple[bytes, int]]] = {}
    for peer, entries in dont_send:
        ids.setdefault(peer, []).extend(entries)
    return [(peer, _seen_value(tuple(entries))) for peer, entries in ids.items()]


def _state_value(state: RouterState) -> RouterStateValue:
    # The two caches are structures there, keyed by message ID.
    return {
        "topics": list(state.topics),
        "peer_topics": [(peer, list(topics)) for peer, topics in state.peer_topics],
        "mesh": [(topic, list(peers)) for topic, peers in state.mesh],
        "fanout": [(topic, list(peers)) for topic, peers in state.fanout],
        "last_publish": list(state.last_publish),
        "backoff": list(state.backoff),
        "outbound": list(state.outbound),
        "explicit": list(state.explicit),
        "mcache": _mcache_value(state.mcache),
        "seen": _seen_value(state.seen),
        # The four counts are fields of one structure there.
        "counts": {
            "ihaves": list(state.ihaves),
            "requested": list(state.requested),
            "answered": list(state.answered),
            "idontwants": list(state.idontwants),
        },
        "dont_send": _dont_send_value(state.dont_send),
        "peer_extensions": [
            (peer, _extensions_value(extensions)) for peer, extensions in state.peer_extensions
        ],
    }


def _mcache(value: MessageCacheValue) -> tuple[tuple[tuple[bytes, Message], ...], ...]:
    # Each window lists its IDs with the newest message of each.
    messages = {id_: _message(message) for id_, message, _ in value["messages"]}
    return tuple(
        tuple((id_, messages[id_]) for id_, _ in window if id_ in messages)
        for window in value["windows"]
    )


def _state(value: RouterStateValue) -> RouterState:
    counts = value["counts"]
    return RouterState(
        topics=tuple(value["topics"]),
        peer_topics=tuple((peer, tuple(topics)) for peer, topics in value["peer_topics"]),
        mesh=tuple((topic, tuple(peers)) for topic, peers in value["mesh"]),
        fanout=tuple((topic, tuple(peers)) for topic, peers in value["fanout"]),
        last_publish=tuple(value["last_publish"]),
        backoff=tuple(value["backoff"]),
        outbound=tuple(value["outbound"]),
        explicit=tuple(value["explicit"]),
        mcache=_mcache(value["mcache"]),
        seen=tuple(value["seen"]["times"]),
        ihaves=tuple(counts["ihaves"]),
        requested=tuple(counts["requested"]),
        answered=tuple(counts["answered"]),
        idontwants=tuple(counts["idontwants"]),
        dont_send=tuple((peer, tuple(ids["times"])) for peer, ids in value["dont_send"]),
        peer_extensions=tuple(
            (peer, _extensions(extensions)) for peer, extensions in value["peer_extensions"]
        ),
    )


def _standing_value(standing: Mapping[bytes, Standing]) -> list[tuple[bytes, StandingValue]]:
    return [
        (
            peer,
            {
                "negative": s.negative,
                "below_gossip": s.below_gossip,
                "below_publish": s.below_publish,
                "below_graylist": s.below_graylist,
            },
        )
        for peer, s in standing.items()
    ]


def _out(value: OutValue) -> Out:
    return Out(
        forward=tuple((peer, _message(m)) for peer, m in value["forward"]),
        answers=tuple((peer, _message(m)) for peer, m in value["answers"]),
        control=tuple((peer, _control(c)) for peer, c in value["control"]),
        delivered=tuple(_message(m) for m in value["delivered"]),
        events=tuple((peer, event) for peer, event in value["events"]),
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
        _rpc_value(rpc),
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
        _message_value(message),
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


def disconnect(*, peer: bytes, state: RouterState) -> tuple[RouterState, Out]:
    """The state after a peer disconnects, and its departure from each mesh that held it."""
    # The router forgets the peer, so its next RPC counts as a first RPC again.
    new_state, out = _native.gossip_disconnect(peer, _state_value(state))
    return _state(new_state), _out(out)


__all__ = [
    "ClientChoices",
    "GossipError",
    "GossipsubParameters",
    "Out",
    "RouterState",
    "ScoreEvent",
    "Standing",
    "ValidationResult",
    "disconnect",
    "heartbeat",
    "join",
    "leave",
    "parameters",
    "publish",
    "receive_rpc",
]
