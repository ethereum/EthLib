"""The partial message extension in the gossipsub router, against its rules for a receiver."""

from dataclasses import replace

from ethlib.networking import gossip
from ethlib.networking.gossip.router import (
    ClientChoices,
    Out,
    RouterState,
    Standing,
    ValidationResult,
    disconnect,
    heartbeat,
    parameters,
    publish,
    publish_partial,
    receive_rpc,
    report_partial,
    send_partials,
)
from ethlib.networking.gossip.rpc import (
    Control,
    ControlExtensions,
    Message,
    PartialMessagesExtension,
    Rpc,
    SubOpts,
)

# The rules are in libp2p/specs at commit 5f432e114507f910297e3c1093c0b9e0eed9a1f6.
# They are in pubsub/gossipsub/partial-messages.md.
# The subscription rules and the behaviour table are in "Changes to SubOpts".
# Gossip follows "Partial Message Gossip", and delivery "Application-Library Interface".
# Scoring follows "Peer Scoring on Protocol Violations" of pubsub/gossipsub/gossipsub-v1.3.md.
# None of these documents publishes vectors, so each case below is built by hand.

FORK = "fusaka"
# The payload cap of the consensus layer, MAX_PAYLOAD_SIZE: 10 MiB.
MAX_PAYLOAD_SIZE = 10 * 2**20
TOPIC = "/eth2/b5303f2a/data_column_sidecar_0/ssz_snappy"
OTHER = "/eth2/b5303f2a/data_column_sidecar_1/ssz_snappy"
A, B, C, D = b"peer-a", b"peer-b", b"peer-c", b"peer-d"
GROUP = b"\x00group"

PARAMS = parameters(12000, 32)
NOW = 100_000
# This node asks for partial messages on TOPIC only.
CHOICES = ClientChoices(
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
# A node with no partial message support on any topic.
FULL_ONLY = replace(CHOICES, partial_requests=())

M = Message(data=b"column", topic=TOPIC)
M_ID = gossip.message_id(FORK, TOPIC.encode(), M.data, max_payload_size=MAX_PAYLOAD_SIZE)
PARTIAL = ControlExtensions(partial_messages=True)

# A, B and C subscribe to TOPIC and form its mesh, and all three support the extension.
# C asked for partial messages, B can send them, and A said nothing of them.
MIXED = RouterState(
    topics=(TOPIC,),
    peer_topics=((A, (TOPIC,)), (B, (TOPIC,)), (C, (TOPIC,))),
    mesh=((TOPIC, (A, B, C)),),
    peer_extensions=((A, PARTIAL), (B, PARTIAL), (C, PARTIAL)),
    peer_partial=(((B, TOPIC), "sends"), ((C, TOPIC), "requests")),
)
# MIXED, where D also advertised the extension in its first RPC.
ADVERTISED = replace(MIXED, peer_extensions=(*MIXED.peer_extensions, (D, PARTIAL)))


def _receive(
    src: bytes,
    rpc: Rpc,
    state: RouterState,
    *,
    choices: ClientChoices = CHOICES,
    standing: dict[bytes, Standing] | None = None,
) -> tuple[RouterState, Out]:
    return receive_rpc(
        fork=FORK,
        max_payload_size=MAX_PAYLOAD_SIZE,
        params=PARAMS,
        choices=choices,
        backoff_ms=30_000,
        prune_backoff_ms=60_000,
        standing={} if standing is None else standing,
        validation={M_ID: "accept"},
        now_ms=NOW,
        src=src,
        rpc=rpc,
        state=state,
    )


def _partial(
    topic: str = TOPIC, *, data: bytes | None = None, metadata: bytes | None = None
) -> PartialMessagesExtension:
    return PartialMessagesExtension(
        topic_id=topic.encode(), group_id=GROUP, partial_message=data, parts_metadata=metadata
    )


def _send(
    messages: list[tuple[bytes, PartialMessagesExtension]],
    state: RouterState = MIXED,
    choices: ClientChoices = CHOICES,
) -> Out:
    return send_partials(params=PARAMS, choices=choices, messages=messages, state=state)


def test_subscriptions_set_the_partial_mode_of_each_topic() -> None:
    rpc = Rpc(
        subscriptions=(
            SubOpts(subscribe=True, topic_id=TOPIC, requests_partial=True),
            SubOpts(subscribe=True, topic_id=OTHER, supports_sending_partial=True),
        )
    )
    state, _ = _receive(D, rpc, RouterState())
    # A peer that asks for partial messages can send them, even with its other flag unset.
    assert set(state.peer_partial) == {((D, TOPIC), "requests"), ((D, OTHER), "sends")}


def test_later_subscription_replaces_the_partial_mode() -> None:
    state, _ = _receive(D, Rpc(subscriptions=(SubOpts(subscribe=True, topic_id=TOPIC),)), MIXED)
    first = SubOpts(subscribe=True, topic_id=TOPIC, requests_partial=True)
    later = SubOpts(subscribe=True, topic_id=TOPIC, supports_sending_partial=True)
    state, _ = _receive(D, Rpc(subscriptions=(first, later)), state)
    assert ((D, TOPIC), "sends") in state.peer_partial
    assert ((D, TOPIC), "requests") not in state.peer_partial


def test_unsubscribe_ignores_the_partial_flags() -> None:
    sub = SubOpts(subscribe=True, topic_id=TOPIC, requests_partial=True)
    state, _ = _receive(D, Rpc(subscriptions=(sub,)), RouterState())
    unsub = replace(sub, subscribe=False, supports_sending_partial=True)
    state, _ = _receive(D, Rpc(subscriptions=(unsub,)), state)
    assert state.peer_partial == ()


def test_forward_skips_the_peer_that_asked_for_partial_messages() -> None:
    # A forwards M, and B gets the full message.
    # C asked for partial messages, so the application sends it the parts in its place.
    _, out = _receive(A, Rpc(publish=(M,)), MIXED)
    assert out.forward == ((B, M),)
    assert out.partial_forward == ((C, TOPIC),)


def test_forward_sends_full_messages_when_this_node_supports_no_partial() -> None:
    _, out = _receive(A, Rpc(publish=(M,)), MIXED, choices=FULL_ONLY)
    assert out.forward == ((B, M), (C, M))
    assert out.partial_forward == ()


def test_forward_ignores_the_flags_of_a_peer_without_the_extension() -> None:
    state = replace(MIXED, peer_extensions=((A, PARTIAL), (B, PARTIAL), (C, None)))
    _, out = _receive(A, Rpc(publish=(M,)), state)
    assert out.forward == ((B, M), (C, M))


def test_forward_skips_an_explicit_peer_that_asked_for_partial_messages() -> None:
    # D is explicit, outside the mesh, and asked for partial messages on TOPIC.
    state = replace(
        ADVERTISED,
        explicit=(D,),
        peer_partial=(*MIXED.peer_partial, ((D, TOPIC), "requests")),
    )
    _, out = _receive(A, Rpc(publish=(M,)), state)
    assert out.forward == ((B, M),)
    assert out.partial_forward == ((C, TOPIC), (D, TOPIC))
    # Without its request, D gets the full message, as every explicit peer does.
    _, out = _receive(A, Rpc(publish=(M,)), replace(state, peer_partial=MIXED.peer_partial))
    assert out.forward == ((B, M), (D, M))


def test_publish_skips_the_peer_that_asked_for_partial_messages() -> None:
    _, out = publish(
        fork=FORK,
        max_payload_size=MAX_PAYLOAD_SIZE,
        params=PARAMS,
        choices=CHOICES,
        standing={},
        now_ms=NOW,
        message=M,
        state=MIXED,
    )
    assert out.forward == ((A, M), (B, M))
    assert out.partial_forward == ((C, TOPIC),)


def test_partial_message_reaches_the_application_with_its_sender() -> None:
    # This node asks for partial messages on TOPIC, so data there is no violation.
    x = _partial(data=b"cells", metadata=b"bitmap")
    _, out = _receive(D, Rpc(partial_message=x), ADVERTISED)
    assert out.delivered_partials == ((D, x),)
    assert out.events == ()


def test_partial_data_on_an_unrequested_topic_names_a_violation() -> None:
    x = _partial(OTHER, data=b"cells")
    _, out = _receive(D, Rpc(partial_message=x), ADVERTISED)
    # The application still gets the message, and the score gets the violation last.
    assert out.delivered_partials == ((D, x),)
    assert out.events == ((D, "unrequested_partial"),)


def test_first_rpc_that_advertises_the_extension_can_name_a_violation() -> None:
    rpc = Rpc(control=Control(extensions=PARTIAL), partial_message=_partial(OTHER, data=b"cells"))
    _, out = _receive(D, rpc, RouterState())
    assert out.events == ((D, "unrequested_partial"),)


def test_partial_message_from_a_peer_without_the_extension_is_dropped() -> None:
    # D sent no Extensions control message, and the extension needs both nodes to support it.
    # So the application gets nothing, and the score gets no event.
    x = _partial(OTHER, data=b"cells")
    _, out = _receive(D, Rpc(partial_message=x), MIXED)
    assert out.delivered_partials == ()
    assert out.events == ()
    # Data on a requested topic is dropped too.
    _, out = _receive(D, Rpc(partial_message=_partial(data=b"cells")), MIXED)
    assert out.delivered_partials == ()


def test_partial_data_where_this_node_only_sends_names_a_violation() -> None:
    # This node can send partial messages on OTHER, but does not ask for them there.
    sends = replace(FULL_ONLY, partial_supports=(OTHER,))
    rpc = Rpc(partial_message=_partial(OTHER, data=b"cells"))
    _, out = _receive(D, rpc, ADVERTISED, choices=sends)
    assert out.events == ((D, "unrequested_partial"),)


def test_partial_data_on_a_topic_in_grace_is_no_violation() -> None:
    # This node stopped asking on OTHER, and D may not have read that yet.
    grace = replace(CHOICES, partial_grace=(OTHER,))
    rpc = Rpc(partial_message=_partial(OTHER, data=b"cells"))
    _, out = _receive(D, rpc, ADVERTISED, choices=grace)
    assert out.events == ()


def test_grace_alone_sends_no_partial_message() -> None:
    # A topic in grace is not one on which this node supports partial messages.
    grace = replace(FULL_ONLY, partial_grace=(TOPIC,))
    x = _partial(data=b"cells", metadata=b"bitmap")
    assert _send([(C, x), (B, x)], choices=grace).partials == ()
    _, out = _receive(A, Rpc(publish=(M,)), MIXED, choices=grace)
    assert out.forward == ((B, M), (C, M))


def test_parts_metadata_on_an_unrequested_topic_is_no_violation() -> None:
    _, out = _receive(D, Rpc(partial_message=_partial(OTHER, metadata=b"bitmap")), ADVERTISED)
    assert out.events == ()


def test_partial_data_on_a_topic_that_is_not_utf8_names_a_violation() -> None:
    x = PartialMessagesExtension(topic_id=b"\xff", group_id=GROUP, partial_message=b"cells")
    _, out = _receive(D, Rpc(partial_message=x), ADVERTISED)
    assert out.events == ((D, "unrequested_partial"),)


def test_graylisted_peer_gets_no_delivery_and_no_event() -> None:
    standing = {D: Standing(below_graylist=True)}
    rpc = Rpc(partial_message=_partial(OTHER, data=b"cells"))
    _, out = _receive(D, rpc, MIXED, standing=standing)
    assert out == Out()


def test_send_keeps_data_for_the_peer_that_asked() -> None:
    x = _partial(data=b"cells", metadata=b"bitmap")
    assert _send([(C, x)]).partials == ((C, x),)


def test_send_strips_the_data_for_a_peer_that_can_only_send() -> None:
    x = _partial(data=b"cells", metadata=b"bitmap")
    assert _send([(B, x)]).partials == ((B, replace(x, partial_message=None)),)


def test_send_drops_what_a_peer_may_not_get() -> None:
    # B can only send, so data alone leaves it nothing.
    # A said nothing of partial messages.
    out = _send([(B, _partial(data=b"cells")), (A, _partial(metadata=b"bitmap"))])
    assert out.partials == ()


def test_send_drops_everything_on_a_topic_this_node_does_not_support() -> None:
    x = _partial(data=b"cells", metadata=b"bitmap")
    assert _send([(C, x), (B, x)], choices=FULL_ONLY).partials == ()


def test_send_drops_a_topic_that_is_not_utf8() -> None:
    x = PartialMessagesExtension(topic_id=b"\xff", group_id=GROUP, partial_message=b"cells")
    assert _send([(C, x)]).partials == ()


def test_publish_partial_goes_to_the_mesh_peers_that_take_partial_messages() -> None:
    # Each peer maps to its parts, then its metadata.
    # The router adds the topic and the group.
    parts = {
        A: (None, b"bitmap"),
        B: (b"cells", b"bitmap"),
        C: (b"cells", None),
    }
    _, out = publish_partial(
        params=PARAMS,
        choices=CHOICES,
        standing={},
        now_ms=NOW,
        topic=TOPIC,
        group_id=GROUP,
        parts=parts,
        state=MIXED,
    )
    assert out.partials == (
        (B, _partial(metadata=b"bitmap")),
        (C, _partial(data=b"cells")),
    )
    assert out.forward == ()


def test_publish_partial_sends_nothing_to_a_peer_without_parts() -> None:
    _, out = publish_partial(
        params=PARAMS,
        choices=CHOICES,
        standing={},
        now_ms=NOW,
        topic=TOPIC,
        group_id=GROUP,
        parts={},
        state=MIXED,
    )
    assert out.partials == ()


def test_gossip_lists_the_partial_peer_in_place_of_an_ihave() -> None:
    # This node holds M; A and B are outside the mesh, and only B asked for partial messages.
    state = RouterState(
        topics=(TOPIC,),
        peer_topics=((A, (TOPIC,)), (B, (TOPIC,))),
        mesh=((TOPIC, ()),),
        mcache=(((M_ID, M),),),
        peer_extensions=((A, PARTIAL), (B, PARTIAL)),
        peer_partial=(((B, TOPIC), "requests"),),
    )
    # A negative score keeps both peers out of the mesh, so both are gossip candidates.
    standing = {A: Standing(negative=True), B: Standing(negative=True)}
    _, out = heartbeat(
        params=PARAMS, choices=CHOICES, ranking=(), standing=standing, now_ms=NOW, state=state
    )
    ihave_peers = [peer for peer, control in out.control if control.ihave]
    assert ihave_peers == [A]
    assert out.partial_gossip == ((B, TOPIC),)


def test_report_names_a_delivery_of_the_validated_parts() -> None:
    # The application validated new parts from D and invalid parts from A.
    reports: list[tuple[bytes, str, ValidationResult]] = [
        (D, TOPIC, "accept"),
        (A, TOPIC, ("reject", "bad cell proof")),
    ]
    out = report_partial(reports=reports, state=MIXED)
    assert out.events == (
        (D, ("partial_delivery", TOPIC, "accept")),
        (A, ("partial_delivery", TOPIC, ("reject", "bad cell proof"))),
    )
    assert replace(out, events=()) == Out()


def test_report_on_a_topic_this_node_has_not_joined_names_nothing() -> None:
    out = report_partial(reports=[(D, OTHER, "accept")], state=MIXED)
    assert out == Out()


def test_disconnect_forgets_the_partial_modes_of_the_peer() -> None:
    state, _ = disconnect(peer=C, state=MIXED)
    assert state.peer_partial == (((B, TOPIC), "sends"),)
