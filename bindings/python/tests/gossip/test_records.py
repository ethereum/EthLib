"""The values that the gossip exports return have the records that the stub states."""

from collections.abc import Mapping

from ethlib.cryptography import _native
from ethlib.networking import gossip
from ethlib.networking.gossip import router, rpc
from ethlib.networking.gossip._types import (
    GossipsubParametersValue,
    OutValue,
    RouterStateValue,
    RpcValue,
)
from records import conforms

FORK = "fusaka"
# The payload cap of the consensus layer, MAX_PAYLOAD_SIZE: 10 MiB.
MAX_PAYLOAD_SIZE = 10 * 2**20
TOPIC = "/eth2/b5303f2a/beacon_block/ssz_snappy"
A, B, C = b"peer-a", b"peer-b", b"peer-c"
ID = bytes(20)

PARAMS = router.parameters(12000, 32)
CHOICES = router.ClientChoices(
    d_score=4,
    d_out=2,
    gossip_factor=(1, 4),
    gossip_round_up=True,
    flood_publish=False,
    prune_backoff_s=60,
    unsubscribe_backoff_s=10,
    max_ihave_messages=10,
    max_ihave_length=5000,
    gossip_retransmission=3,
    max_idontwant_messages=2,
    partial_requests=(TOPIC,),
)
MESSAGE = rpc.Message(data=b"block", topic=TOPIC)

# Every field of an RPC holds a value, so each nested record is read.
FULL = rpc.Rpc(
    subscriptions=(rpc.SubOpts(subscribe=True, topic_id=TOPIC, requests_partial=True),),
    publish=(MESSAGE,),
    control=rpc.Control(
        ihave=(rpc.IHave(topic_id=TOPIC, message_ids=(ID,)),),
        iwant=(rpc.IWant(message_ids=(ID,)),),
        graft=(rpc.Graft(topic_id=TOPIC),),
        prune=(
            rpc.Prune(
                topic_id=TOPIC,
                peers=(rpc.PeerInfo(peer_id=B, signed_peer_record=b"record"),),
                backoff=60,
            ),
        ),
        idontwant=(rpc.IDontWant(message_ids=(ID,)),),
        extensions=rpc.ControlExtensions(partial_messages=True),
    ),
    partial_message=rpc.PartialMessagesExtension(
        topic_id=b"topic", group_id=b"group", partial_message=b"part", parts_metadata=None
    ),
)

# A second block on the topic, which A sends after B asked for partial messages.
SECOND = rpc.Message(data=b"second block", topic=TOPIC)

OTHER = "/eth2/b5303f2a/voluntary_exit/ssz_snappy"
EXIT = rpc.Message(data=b"exit", topic=OTHER)

# A router that has joined the topic with A in its mesh, and that knows B too.
# A is outbound and B explicit, so both lists hold a peer.
JOINED = router.RouterState(
    topics=(TOPIC,),
    peer_topics=((A, (TOPIC, OTHER)), (B, (TOPIC, OTHER))),
    mesh=((TOPIC, (A,)),),
    outbound=(A,),
    explicit=(B,),
    seen=((ID, 1000),),
    ihaves=((A, 1),),
    requested=((A, 1),),
    answered=(((A, ID), 1),),
)

# C asked for partial messages and is outside the mesh, so the heartbeat lists it for gossip.
# Its negative score keeps it out of the mesh.
GOSSIP = router.RouterState(
    topics=(TOPIC,),
    peer_topics=((C, (TOPIC,)),),
    mesh=((TOPIC, ()),),
    mcache=(((ID, MESSAGE),),),
    peer_extensions=((C, rpc.ControlExtensions(partial_messages=True)),),
    peer_partial=(((C, TOPIC), "requests"),),
)


def _id(message: rpc.Message) -> bytes:
    """The ID of a message at the fork of these tests."""
    return gossip.message_id(
        FORK, message.topic.encode(), message.data, max_payload_size=MAX_PAYLOAD_SIZE
    )


def _empty(value: Mapping[str, object]) -> list[str]:
    """The keys of a value whose list is empty, so that no item of it is checked."""
    return [key for key, item in value.items() if item == []]


def test_parameters_conform() -> None:
    assert conforms(_native.gossip_parameters(12000, 32), GossipsubParametersValue)


def test_decoded_rpc_conforms() -> None:
    value = _native.gossip_rpc_decode(MAX_PAYLOAD_SIZE, rpc.encode(FULL))
    assert conforms(value, RpcValue)


def test_states_and_outs_of_the_steps_conform() -> None:
    params = router._params_value(PARAMS)
    choices = router._choices_value(CHOICES)
    # Publishing on a topic the router has not joined fills the fanout and the last publish.
    state, published = _native.gossip_publish(
        FORK,
        MAX_PAYLOAD_SIZE,
        params,
        choices,
        [],
        1000,
        rpc._message_value(EXIT),
        router._state_value(JOINED),
    )
    # B publishes and grafts, and A asks for the cached message, so the router forwards and answers.
    asks = rpc.Rpc(control=rpc.Control(iwant=(rpc.IWant(message_ids=(_id(EXIT),)),)))
    state, forwarded = _native.gossip_receive_rpc(
        FORK,
        MAX_PAYLOAD_SIZE,
        params,
        choices,
        30_000,
        60_000,
        [],
        [(_id(MESSAGE), "accept")],
        2000,
        B,
        rpc._rpc_value(FULL),
        state,
    )
    # A sends the second block, and the explicit peer B gets partial messages in its place.
    _, skipped = _native.gossip_receive_rpc(
        FORK,
        MAX_PAYLOAD_SIZE,
        params,
        choices,
        30_000,
        60_000,
        [],
        [(_id(SECOND), "accept")],
        2500,
        A,
        rpc._rpc_value(rpc.Rpc(publish=(SECOND,))),
        state,
    )
    state, answered = _native.gossip_receive_rpc(
        FORK,
        MAX_PAYLOAD_SIZE,
        params,
        choices,
        30_000,
        60_000,
        [],
        [],
        3000,
        A,
        rpc._rpc_value(asks),
        state,
    )
    # B asked for partial messages on the topic, so the application can send it one.
    part = rpc.PartialMessagesExtension(
        topic_id=TOPIC.encode(), group_id=b"group", partial_message=b"part", parts_metadata=None
    )
    sent = _native.gossip_send_partials(
        params, choices, [(B, rpc._partial_message_value(part))], state
    )
    # The application validated the part from B.
    reported = _native.gossip_report_partial([(B, TOPIC, "accept")], state)
    # Leaving the topic sends a PRUNE to each peer of its mesh.
    left, pruned = _native.gossip_leave(params, choices, 4000, TOPIC, state)
    standing = router._standing_value({C: router.Standing(negative=True)})
    _, gossiped = _native.gossip_heartbeat(
        params, choices, [], standing, 5000, router._state_value(GOSSIP)
    )
    outs = (published, forwarded, skipped, answered, sent, reported, pruned, gossiped)
    assert all(conforms(value, RouterStateValue) for value in (state, left))
    assert all(conforms(value, OutValue) for value in outs)
    # Each list of the state and of the outputs holds an item, so each item type is checked.
    assert _empty(state) == []
    assert _empty(state["mcache"]) == _empty(state["seen"]) == _empty(state["counts"]) == []
    # A list is checked when one of the outputs holds an item in it.
    empty = [set(_empty(out)) for out in outs]
    assert set.intersection(*empty) == set()
