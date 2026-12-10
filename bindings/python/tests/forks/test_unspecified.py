"""Exports reject a fork whose rules EthLib does not hold yet."""

import json
from pathlib import Path

import pytest

from ethlib import consensus
from ethlib.errors import EthLibError
from ethlib.execution import blocks, fees, pow as proof_of_work, transactions
from ethlib.execution.network import check_body
from ethlib.networking import enr
from ethlib.precompiles import price, run
from ethlib.serialization import rlp
from ethlib.state import rewards_root, withdrawals_root
from raising import raises
from rlp_items import as_list

_REPO = Path(__file__).resolve().parents[4]
_FILE = _REPO / "tests" / "execution" / "blocks" / "blockchain_tests.json"
_CASES = json.loads(_FILE.read_text())

# The first Amsterdam block of the fixtures after a genesis block, and its header.
AMSTERDAM_BLOCK = next(
    bytes.fromhex(c["rlp"]) for c in _CASES if c["network"] == "Amsterdam" and c["block"] == 0
)
HEADER = rlp.encode(as_list(rlp.decode(AMSTERDAM_BLOCK))[0])

# The first typed transaction of a Prague block, a form that Amsterdam keeps.
TRANSACTION = next(
    t
    for c in _CASES
    if c["network"] == "Prague"
    for t in as_list(rlp.decode(bytes.fromhex(c["rlp"])), 1)
    if isinstance(t, bytes)
)

# The empty state, as the list of its accounts.
EMPTY_STATE = rlp.encode([])

# The identity precompile.
IDENTITY = 4

# Each export that takes a fork, called at that fork.
EXPORTS = {
    "tx_type": lambda f: transactions.tx_type(f, TRANSACTION),
    "tx_hash": lambda f: transactions.tx_hash(f, TRANSACTION),
    "recover_sender": lambda f: transactions.recover_sender(f, TRANSACTION),
    "intrinsic_gas": lambda f: transactions.intrinsic_gas(f, TRANSACTION),
    "check": lambda f: transactions.check(f, 1, TRANSACTION),
    "network_check": lambda f: transactions.network_check(f, TRANSACTION),
    "header_hash": lambda f: blocks.header_hash(f, HEADER),
    "reencode": lambda f: blocks.reencode(f, AMSTERDAM_BLOCK),
    "transactions_root": lambda f: blocks.transactions_root(f, AMSTERDAM_BLOCK),
    "withdrawals_root": lambda f: blocks.withdrawals_root(f, AMSTERDAM_BLOCK),
    "validate_header": lambda f: blocks.validate_header(f, f, HEADER, HEADER),
    "check_header": lambda f: blocks.check_header(f, f, HEADER, HEADER),
    "validate_size": lambda f: blocks.validate_size(f, AMSTERDAM_BLOCK),
    "receipt_reencode": lambda f: blocks.receipt_reencode(f, b""),
    "receipt_logs_bloom": lambda f: blocks.receipt_logs_bloom(f, b""),
    "state_withdrawals_root": lambda f: withdrawals_root(f, EMPTY_STATE, AMSTERDAM_BLOCK),
    "state_rewards_root": lambda f: rewards_root(f, EMPTY_STATE, AMSTERDAM_BLOCK),
    "base_fee_per_blob_gas": lambda f: fees.get_base_fee_per_blob_gas(f, 0),
    "excess_blob_gas": lambda f: fees.calc_excess_blob_gas(f, 0, 0, 1),
    "block_difficulty": lambda f: proof_of_work.block_difficulty(f, 1, 1, 0, 1, 0),
    "seal_hash": lambda f: proof_of_work.seal_hash(f, HEADER),
    "check_proof_of_work": lambda f: proof_of_work.check_proof_of_work(f, HEADER),
    "validate_ommers": lambda f: proof_of_work.validate_ommers(
        f, [], AMSTERDAM_BLOCK, check_seal=False
    ),
    "precompile_run": lambda f: run(f, IDENTITY, b"", 10**6),
    "precompile_price": lambda f: price(f, IDENTITY, b""),
    "consensus_entries": lambda f: enr.consensus_entries(f, b""),
    "consensus_parameters": lambda f: consensus.parameters("mainnet", f),
    "ssz_static": lambda f: consensus.ssz_static("mainnet", f, "Checkpoint", bytes(40)),
    "api_json": lambda f: consensus.api_json("mainnet", f, "Checkpoint", bytes(40)),
    "api_ssz": lambda f: consensus.api_ssz(
        "mainnet", f, "Checkpoint", {"epoch": "0", "root": "0x" + "00" * 32}
    ),
    "check_body": lambda f: check_body(f, HEADER, rlp.encode([[], [], []])),
    "fork_choice": lambda f: consensus.fork_choice("minimal", f, b"", b"", []),
    "is_optimistic_node": lambda f: consensus.is_optimistic_node(
        "minimal", f, b"", b"", [], [], bytes(32)
    ),
    "compute_new_state_root": lambda f: consensus.compute_new_state_root("minimal", f, b"", b""),
    "gossip_validation": lambda f: consensus.gossip_validation(
        "minimal", f, b"", b"", "beacon_block", []
    ),
    "api_post": lambda f: consensus.api_post("minimal", f, b"", b"", []),
}

# The consensus exports of the fork choice, of gossip and of the publish endpoints.
# Their rules hold at Glamsterdam, Hegotá and PQ.
FORK_CHOICE = {
    "fork_choice",
    "is_optimistic_node",
    "compute_new_state_root",
    "gossip_validation",
    "api_post",
}

# The exports whose rules hold at Glamsterdam:
# - the forms of transactions, blocks and receipts
# - the checks of a header and of a transaction
# - the check of the network form of a transaction
# - the check of a block body
# - the blob schedule
# - proof of work
# - the precompiles
# - the preset parameters of Gloas
# - the containers that Gloas keeps, such as a checkpoint
# - the fork choice, gossip and the publish endpoints
AT_GLAMSTERDAM = {
    "tx_type",
    "tx_hash",
    "recover_sender",
    "header_hash",
    "reencode",
    "transactions_root",
    "withdrawals_root",
    "validate_header",
    "validate_size",
    "receipt_reencode",
    "receipt_logs_bloom",
    "state_withdrawals_root",
    "base_fee_per_blob_gas",
    "excess_blob_gas",
    "block_difficulty",
    "seal_hash",
    "check_proof_of_work",
    "precompile_run",
    "precompile_price",
    "consensus_parameters",
    "check_header",
    "state_rewards_root",
    "validate_ommers",
    "intrinsic_gas",
    "check",
    "ssz_static",
    "api_json",
    "api_ssz",
    "check_body",
    "network_check",
    *FORK_CHOICE,
}

# The exports whose rules hold at Hegotá:
# - the forms of transactions, blocks and receipts
# - the checks of a header, of a transaction and of a block body
# - the check of the network form of a transaction
# - the check of ommers, and the state roots after withdrawals and rewards
# - the blob schedule, which Hegotá keeps from BPO2
# - the precompiles
# - the preset parameters of Heze
# - the containers that Heze keeps, such as a checkpoint
# - the fork choice, gossip and the publish endpoints
#
# Proof of work stays rejected at Hegotá.
AT_HEGOTA = {
    "tx_type",
    "tx_hash",
    "recover_sender",
    "intrinsic_gas",
    "check",
    "header_hash",
    "reencode",
    "transactions_root",
    "withdrawals_root",
    "validate_header",
    "check_header",
    "validate_size",
    "validate_ommers",
    "receipt_reencode",
    "receipt_logs_bloom",
    "state_withdrawals_root",
    "state_rewards_root",
    "check_body",
    "base_fee_per_blob_gas",
    "excess_blob_gas",
    "precompile_run",
    "precompile_price",
    "consensus_parameters",
    "ssz_static",
    "api_json",
    "api_ssz",
    "network_check",
    *FORK_CHOICE,
}


def _rejects(export: str, fork: str) -> None:
    with raises(EthLibError, f"fork {fork} not yet specified") as error:
        EXPORTS[export](fork)
    assert error.value.code == 0


# The exports whose rules hold at PQ:
# - the containers that PQ keeps, such as a checkpoint
# - the fork choice, gossip and the publish endpoints
AT_PQ = {"ssz_static", *FORK_CHOICE}


@pytest.mark.parametrize("export", sorted(set(EXPORTS) - AT_PQ))
def test_pq_is_not_yet_specified(export: str) -> None:
    # PQ changes the consensus layer, and EthLib holds none of its rules behind these exports.
    _rejects(export, "pq")


@pytest.mark.parametrize("export", sorted(AT_PQ))
def test_pq_passes_the_fork_check(export: str) -> None:
    # The export reads the fork, then may reject the input for another reason.
    try:
        EXPORTS[export]("pq")
    except EthLibError as error:
        assert "not yet specified" not in error.message


# Exports of the light client, each called at a fork.
LIGHT_CLIENT = {
    "block_to_light_client_header": lambda f: consensus.block_to_light_client_header(
        "minimal", f, b""
    ),
    "light_client_update_proofs": lambda f: consensus.light_client_update_proofs(
        "minimal", f, "LightClientUpdate", b""
    ),
    "light_client_sync": lambda f: consensus.light_client_sync(
        "minimal", f, "altair", bytes(32), bytes(32), b"", []
    ),
}


@pytest.mark.parametrize("export", sorted(LIGHT_CLIENT))
def test_pq_has_no_light_client(export: str) -> None:
    # PQ removes the light client, so its exports name that, not a fork without its rules.
    with raises(EthLibError, "pq has no light client") as error:
        LIGHT_CLIENT[export]("pq")
    assert error.value.code == 0


# The gossip topics that PQ removes, by their base names.
REMOVED_AT_PQ = (
    "voluntary_exit",
    "sync_committee",
    "sync_committee_contribution_and_proof",
    "bls_to_execution_change",
)


def _base(topic: str) -> str:
    """The base name of a topic, without the ID of its subnet."""
    return topic.rstrip("0123456789").removesuffix("_")


def test_removed_topics_follow_the_topics_of_each_fork() -> None:
    # The export rejects exactly the topics that Heze carries and PQ does not.
    # The light client topics leave too, and the light client exports reject PQ as a whole.
    heze = {_base(topic) for topic in consensus.gossip_topics("hegota")}
    pq = {_base(topic) for topic in consensus.gossip_topics("pq")}
    light_client = {"light_client_finality_update", "light_client_optimistic_update"}
    assert heze - pq == set(REMOVED_AT_PQ) | light_client


@pytest.mark.parametrize("topic", REMOVED_AT_PQ)
def test_pq_removes_gossip_topics(topic: str) -> None:
    # PQ removes exits, sync committees and changes of credentials, and with them their topics.
    with raises(EthLibError, f"pq removes the topic {topic}") as error:
        consensus.gossip_validation("minimal", "pq", b"", b"", topic, [])
    assert error.value.code == 0
    with raises(EthLibError, f"pq removes the topic {topic}") as error:
        consensus.api_gossip_event("minimal", "pq", topic, b"")
    assert error.value.code == 0


@pytest.mark.parametrize("export", sorted(set(EXPORTS) - AT_HEGOTA))
def test_hegota_is_not_yet_specified(export: str) -> None:
    _rejects(export, "hegota")


@pytest.mark.parametrize("export", sorted(AT_HEGOTA))
def test_hegota_passes_the_fork_check(export: str) -> None:
    # The export reads the fork, then may reject the input for another reason.
    try:
        EXPORTS[export]("hegota")
    except EthLibError as error:
        assert "not yet specified" not in error.message


# The exports of the execution layer among them, which hold at the provisional fork too.
# The consensus layer has no rule of its own there, and its exports reject it.
AT_PROVISIONAL = (
    AT_HEGOTA - {"consensus_parameters", "ssz_static", "api_json", "api_ssz"} - FORK_CHOICE
)


@pytest.mark.parametrize("export", sorted(set(EXPORTS) - AT_PROVISIONAL))
def test_provisional_is_not_yet_specified(export: str) -> None:
    _rejects(export, "provisional")


@pytest.mark.parametrize("export", sorted(AT_PROVISIONAL))
def test_provisional_passes_the_fork_check(export: str) -> None:
    # The export reads the fork, then may reject the input for another reason.
    try:
        EXPORTS[export]("provisional")
    except EthLibError as error:
        assert "not yet specified" not in error.message


@pytest.mark.parametrize("export", sorted(set(EXPORTS) - AT_GLAMSTERDAM))
def test_glamsterdam_is_not_yet_specified(export: str) -> None:
    # Glamsterdam changes these rules, and EthLib does not hold the changes yet.
    _rejects(export, "glamsterdam")


@pytest.mark.parametrize("export", sorted(AT_GLAMSTERDAM))
def test_glamsterdam_passes_the_fork_check(export: str) -> None:
    # The export reads the fork, then may reject the input for another reason.
    try:
        EXPORTS[export]("glamsterdam")
    except EthLibError as error:
        assert "not yet specified" not in error.message


def test_glamsterdam_transaction_and_header() -> None:
    # The Amsterdam transaction and header of the fixture decode at Glamsterdam.
    assert transactions.tx_type("glamsterdam", TRANSACTION) == TRANSACTION[0]
    assert len(blocks.header_hash("glamsterdam", HEADER)) == 32
    assert blocks.reencode("glamsterdam", AMSTERDAM_BLOCK) == AMSTERDAM_BLOCK


@pytest.mark.parametrize("fork", ["bpo2", "bpo3", "bpo4", "bpo5"])
@pytest.mark.parametrize("export", sorted(EXPORTS))
def test_bpo_forks_are_specified(export: str, fork: str) -> None:
    # A BPO fork changes only blob values, so every export holds the rules of BPO2 to BPO5.
    try:
        EXPORTS[export](fork)
    except EthLibError as error:
        assert "not yet specified" not in error.message


@pytest.mark.parametrize("fork", ["bpo1", "bpo2", "bpo3", "bpo4", "bpo5"])
def test_bpo_forks_keep_the_parameters_of_fulu(fork: str) -> None:
    # The preset and the configuration of the beacon chain change at no BPO fork.
    assert consensus.parameters("mainnet", fork) == consensus.parameters("mainnet", "fusaka")
