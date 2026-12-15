"""The stub of the extension types the calls that the extension accepts, and no other."""

from typing import TYPE_CHECKING

from ethlib import consensus, engine
from ethlib.consensus import ApiAnswer, ApiQuery, DepositTree, ForkChoiceStep
from ethlib.cryptography import _native
from ethlib.execution import blocks, rpc
from ethlib.networking import discv5, dnsdisc
from ethlib.networking.libp2p._types import MplexFrameValue
from ethlib.networking.quic import handshake

# Only the type checker reads these calls; typing.assert_type is missing on Python 3.10.
if TYPE_CHECKING:
    from typing import assert_type

    def check_native_signatures(
        config: handshake.Config,
        state: handshake.State,
        message: handshake.FlightMessage,
        node: discv5.LocalNode,
        randoms: discv5.Randoms,
        node_state: discv5.NodeState,
        steps: list[ForkChoiceStep],
        queries: list[ApiQuery],
    ) -> None:
        assert_type(_native.ENR_MAX_RECORD_SIZE, int)
        assert_type(_native.quic_tls_client_start(config), handshake.Step)
        assert_type(_native.quic_tls_server_start(config), handshake.State)
        assert_type(_native.quic_tls_server_step(config, state, message), handshake.Step)
        assert_type(
            _native.discv5_node_step(node, randoms, 0, node_state, b"", 0, b""),
            tuple[discv5.NodeState, list[bytes]],
        )
        assert_type(
            _native.consensus_api_resolve("mainnet", "deneb", b"", b"", steps, True, queries),
            list[ApiAnswer],
        )
        assert_type(_native.consensus_deposit_tree_new(), DepositTree)
        assert_type(_native.mplex_decode(b""), tuple[MplexFrameValue, bytes])

        # Each of these fails at run time, so each must stay a type error.
        # A misspelled constant does not exist.
        _ = _native.ENR_MAX_RECROD_SIZE  # ty: ignore[missing-attribute]
        # The extension does not hold the error classes.
        _ = _native.ForkChoiceError  # ty: ignore[missing-attribute]
        # The extension takes no keyword argument.
        _native.bls_sign(secret_key=b"", message=b"")  # ty: ignore[positional-only-parameter-as-kwarg]
        # A state is not a configuration.
        _native.quic_tls_server_step(state, config, message)  # ty: ignore[invalid-argument-type]
        # An mplex flag is one of the seven names of Flag Values.
        _native.mplex_encode({"stream_id": 0, "flag": "open", "data": b""})  # ty: ignore[invalid-argument-type]

    def check_records(steps: list[ForkChoiceStep]) -> None:
        # A packet and a message are told apart by their flag and their type.
        packet = discv5.decode_packet(b"", b"")
        assert_type(packet, discv5.Packet)
        if packet["flag"] == 1:
            assert_type(packet["enr_seq"], int)
        message = discv5.decode_message(b"")
        if message["type"] == 4:
            assert_type(message["records"], list[bytes | None])
        # An entry is told apart by its type.
        entry = dnsdisc.parse_entry("enrtree-branch:")
        assert_type(entry, dnsdisc.Entry)
        if entry["type"] == "root":
            assert_type(entry["seq"], int)
        elif entry["type"] == "branch":
            assert_type(entry["hashes"], list[bytes])
        elif entry["type"] == "link":
            assert_type(entry["key"], bytes)
        else:
            assert_type(entry["record"], bytes)
        assert_type(discv5.read_whoareyou(b"", b"")["challenge_data"], bytes)
        assert_type(discv5.open_handshake(b"", b"", b"", b"", b"")["keys"], discv5.SessionKeys)
        # A read of the store is told apart from a fast confirmation by its head.
        reads = consensus.fork_choice("mainnet", "deneb", b"", b"", steps)
        assert_type(reads, list[list[consensus.StepRead | consensus.ForkChoiceError | None]])
        read = reads[0][0]
        if isinstance(read, dict):
            if consensus.is_store_read(read):
                assert_type(read["head"]["payload_status"], int)
            else:
                assert_type(read["safe_execution_block_hash"], bytes | None)
        assert_type(consensus.remote_signer_public_keys([]), list[str])
        assert_type(blocks.make_receipts("cancun", b""), tuple[bytes, list[bytes]])
        assert_type(blocks.state_transition({}, b"", [], "cancun", b""), tuple[bytes, bytes])

        # Each of these fails at run time for some kind of its union, so it must stay a type error.
        # A key of one kind of packet is missing from the others.
        _ = packet["enr_seq"]  # ty: ignore[invalid-typed-dict-key]
        # A key of a read of the store is missing from a fast confirmation.
        if isinstance(read, dict):
            _ = read["head"]  # ty: ignore[invalid-typed-dict-key]

    def check_sequences(steps: list[ForkChoiceStep]) -> None:
        # The converter reads a tuple wherever it reads a list, and a wrapper says so.
        _native.trie_hex_prefix((1, 2), False)
        consensus.fork_choice("mainnet", "deneb", b"", b"", tuple(steps))
        # A copied batch is any ordered sequence, such as a range.
        _native.verify_cell_kzg_proof_batch((), range(0), (), ())

        # The extension copies any iterable, but a set has no order, so the stub admits no set.
        _native.bls_aggregate({b""})  # ty: ignore[invalid-argument-type]

        # Each of these fails at run time, so each must stay a type error.
        # A bare str is no list of strs, though it is a sequence of strs.
        consensus.api_registry_query("", "", b"", "", ids="12")  # ty: ignore[invalid-argument-type]
        consensus.api_registry_query("", "", b"", "", statuses="x")  # ty: ignore[invalid-argument-type]
        consensus.api_validator_balances_ssz("", "", b"", ids="12")  # ty: ignore[invalid-argument-type]
        consensus.api_attestation_rewards("", "", b"", 0, ids="12")  # ty: ignore[invalid-argument-type]
        consensus.api_sync_committee_rewards("", "", b"", b"", ids="12")  # ty: ignore[invalid-argument-type]
        consensus.rewards_deltas_batch("", "", "source", b"")  # ty: ignore[invalid-argument-type]
        consensus.state_transitions_across("", "", b"", "x", [])  # ty: ignore[invalid-argument-type]
        engine.rewrite_params("", "[]")  # ty: ignore[invalid-argument-type]
        rpc.serve({}, b"", [], (b"", b"", b""), 1, "{}")  # ty: ignore[invalid-argument-type]
        # A range is neither a list nor a tuple, which is all that the converter reads.
        _native.trie_hex_prefix(range(2), False)  # ty: ignore[invalid-argument-type]

    def check_package_types(hashes: list[str], items: list[dict[str, str]]) -> None:
        # A status name is one of the names of the Engine API, and a forkchoice response has three.
        assert_type(engine.read_payload_status({})[0], engine.PayloadStatusName)
        assert_type(engine.read_forkchoice_response({})[0], engine.ForkchoiceStatusName)
        # The parameters of a request may be built from narrower JSON values.
        engine.new_payload({}, "engine_newPayloadV1", hashes)
        engine.new_payload({}, "engine_newPayloadV1", items)

        # This fails at run time, so it must stay a type error.
        # A bare str is not the list of the parameters of a request.
        engine.new_payload({}, "engine_newPayloadV1", "[]")  # ty: ignore[invalid-argument-type]
