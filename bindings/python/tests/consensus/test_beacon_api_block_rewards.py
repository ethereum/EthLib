"""The Beacon API block rewards, on the blocks of the pinned random, finality and sanity vectors."""

from functools import cache
from math import isqrt
from pathlib import Path
from typing import Any

import pytest

from ethlib import consensus
from ethlib.networking import snappy
from json_values import as_int, as_list, as_object, as_str
from raising import raises
from yaml_values import load

from .containers import FORKS
from .test_transition import FILES

# The groups whose cases hold blocks of one fork.
GROUPS = ("random/random", "finality/finality", "sanity/blocks")

# The forks whose blocks carry their withdrawals, so a test sees what the proposer withdrew.
# From Gloas the withdrawals come from the state, and the balance check stops there.
BALANCE_FORKS = ("phase0", "altair", "bellatrix", "capella", "deneb", "electra", "fulu")

# The Altair incentive weights: the sync reward and the proposer share of each signature.
SYNC_REWARD_WEIGHT = 2
PROPOSER_WEIGHT = 8
WEIGHT_DENOMINATOR = 64

PARTS = ("attestations", "sync_aggregate", "proposer_slashings", "attester_slashings")


def _vendored_cases() -> list[tuple[str, Path]]:
    """Every vendored case of the groups that has a post state, as its fork and directory."""
    return [
        (post.parent.relative_to(FILES).parts[1], post.parent)
        for group in GROUPS
        for post in sorted(FILES.glob(f"minimal/*/{group}/pyspec_tests/*/post.ssz_snappy"))
    ]


def _cases() -> list[pytest.ParameterSet]:
    """Every vendored case of the groups that has a post state, as a parameter of a test."""
    return [pytest.param(fork, case, id=str(case)) for fork, case in _vendored_cases()]


def _read(path: Path) -> bytes:
    return snappy.decompress(path.read_bytes())


def _json(fork: str, kind: str, data: bytes) -> dict[str, Any]:
    return consensus.api_json("minimal", FORKS[fork], kind, data)


def _participant_reward(state: dict[str, Any]) -> int:
    """The sync participant reward of a slot, computed from the active balance of a state."""
    preset = consensus.preset("minimal")
    increment = preset["EFFECTIVE_BALANCE_INCREMENT"]
    epoch = int(state["slot"]) // preset["SLOTS_PER_EPOCH"]
    active = sum(
        int(validator["effective_balance"])
        for validator in state["validators"]
        if int(validator["activation_epoch"]) <= epoch < int(validator["exit_epoch"])
    )
    total = max(increment, active)
    per_increment = increment * preset["BASE_REWARD_FACTOR"] // isqrt(total)
    weighted = per_increment * (total // increment) * SYNC_REWARD_WEIGHT // WEIGHT_DENOMINATOR
    return weighted // preset["SLOTS_PER_EPOCH"] // preset["SYNC_COMMITTEE_SIZE"]


def _credited(fork: str, state: dict[str, Any], body: dict[str, Any], proposer: int) -> bool:
    """Whether a block may change the proposer's balance other than by its rewards."""
    pubkey = state["validators"][proposer]["pubkey"]
    slashed = {
        int(slashing["signed_header_1"]["message"]["proposer_index"])
        for slashing in body["proposer_slashings"]
    } | {
        int(index)
        for slashing in body["attester_slashings"]
        for index in slashing["attestation_1"]["attesting_indices"]
        if index in slashing["attestation_2"]["attesting_indices"]
    }
    requests = body.get("execution_requests", {})
    seated = fork != "phase0" and pubkey in state["current_sync_committee"]["pubkeys"]
    return bool(
        proposer in slashed
        or any(deposit["data"]["pubkey"] == pubkey for deposit in body["deposits"])
        or any(request["source_pubkey"] == pubkey for request in requests.get("consolidations", []))
        or seated
    )


@cache
def _blocks(fork: str, case: Path) -> list[tuple[bytes, bytes, dict[str, Any], bytes]]:
    """Each block of a case: the state at its slot, the block, its rewards and the state after."""
    meta = as_object(load(case / "meta.yaml"))
    verify = "bls_setting" not in meta or as_int(meta, "bls_setting") != 2
    state = _read(case / "pre.ssz_snappy")
    blocks = []
    for index in range(as_int(meta, "blocks_count")):
        block = _read(case / f"blocks_{index}.ssz_snappy")
        slot = int(as_str(_json(fork, "SignedBeaconBlock", block), "message", "slot"))
        gap = slot - int(as_str(_json(fork, "BeaconState", state), "slot"))
        at_slot = consensus.process_slots("minimal", FORKS[fork], state, gap) if gap else state
        rewards = as_object(
            consensus.api_block_rewards("minimal", FORKS[fork], at_slot, block), "data"
        )
        state = consensus.state_transition("minimal", FORKS[fork], state, block, verify)
        blocks.append((at_slot, block, rewards, state))
    return blocks


@pytest.mark.parametrize("fork, case", _cases())
def test_rewards_of_each_block(fork, case):
    for at_slot, block, rewards, after in _blocks(fork, case):
        message = _json(fork, "SignedBeaconBlock", block)["message"]
        state = _json(fork, "BeaconState", at_slot)
        proposer = int(message["proposer_index"])
        assert int(rewards["proposer_index"]) == proposer
        assert int(rewards["total"]) == sum(int(rewards[part]) for part in PARTS)
        if fork == "phase0":
            # Before Altair the attestations pay their proposer at the end of the epoch.
            assert rewards["attestations"] == rewards["sync_aggregate"] == "0"
        else:
            bits = bytes.fromhex(message["body"]["sync_aggregate"]["sync_committee_bits"][2:])
            signatures = sum(bin(byte).count("1") for byte in bits)
            share = _participant_reward(state) * PROPOSER_WEIGHT
            share //= WEIGHT_DENOMINATOR - PROPOSER_WEIGHT
            assert int(rewards["sync_aggregate"]) == share * signatures
        if fork in BALANCE_FORKS and not _credited(fork, state, message["body"], proposer):
            payload = message["body"].get("execution_payload", {})
            withdrawn = sum(
                int(withdrawal["amount"])
                for withdrawal in payload.get("withdrawals", [])
                if int(withdrawal["validator_index"]) == proposer
            )
            before = int(state["balances"][proposer])
            later = int(_json(fork, "BeaconState", after)["balances"][proposer])
            # Only the rewards and the withdrawals of the block move the proposer's balance.
            assert later - before == int(rewards["total"]) - withdrawn


def test_balance_checked_with_rewards():
    # Some blocks that the balance check covers pay their proposer for attestations and signatures.
    checked = [
        rewards
        for fork, case in _vendored_cases()
        if fork in BALANCE_FORKS
        for at_slot, block, rewards, _ in _blocks(fork, case)
        if not _credited(
            fork,
            _json(fork, "BeaconState", at_slot),
            _json(fork, "SignedBeaconBlock", block)["message"]["body"],
            int(rewards["proposer_index"]),
        )
    ]
    assert any(int(rewards["attestations"]) > 0 for rewards in checked)
    assert any(int(rewards["sync_aggregate"]) > 0 for rewards in checked)


def test_block_of_another_slot():
    fork, case = _vendored_cases()[0]
    block = _read(case / "blocks_0.ssz_snappy")
    state = _read(case / "pre.ssz_snappy")
    slot = int(_json(fork, "SignedBeaconBlock", block)["message"]["slot"])
    at_slot = consensus.process_slots(
        "minimal", FORKS[fork], state, slot + 1 - int(_json(fork, "BeaconState", state)["slot"])
    )
    # The block does not apply to a state past its slot, which gives code 500.
    with raises(
        consensus.ConsensusError,
        "Internal error: no block rewards",
    ) as info:
        consensus.api_block_rewards("minimal", FORKS[fork], at_slot, block)
    assert info.value.code == 500


def test_missing_proposer_balance() -> None:
    """The proposer can have a zero balance, but both answers require a balance entry."""
    case = FILES / "minimal/phase0/sanity/blocks/pyspec_tests/attestation"
    at_slot, block, _, _ = _blocks("phase0", case)[0]
    signed = _json("phase0", "SignedBeaconBlock", block)
    proposer = int(as_str(signed, "message", "proposer_index"))
    state = _json("phase0", "BeaconState", at_slot)
    balances = as_list(state, "balances")

    # The block has no slashings and Phase 0 pays for attestations at the epoch transition.
    balances[proposer] = "0"
    zero = consensus.api_ssz("minimal", "phase0", "BeaconState", state)
    rewards = consensus.api_block_rewards("minimal", "phase0", zero, block)
    assert as_str(rewards, "data", "total") == "0"
    assert consensus.api_consensus_block_value("minimal", "phase0", zero, block) == 0

    # Keep the proposer in the registry and end the balances just before its entry.
    state["balances"] = balances[:proposer]
    missing = consensus.api_ssz("minimal", "phase0", "BeaconState", state)
    with raises(consensus.ConsensusError, "Internal error: no block rewards") as info:
        consensus.api_block_rewards("minimal", "phase0", missing, block)
    assert info.value.code == 500
    message = (
        "EthLib.Consensus.TransitionError.accessor "
        f"(EthLib.Consensus.AccessorError.indexOutOfRange {proposer})"
    )
    with raises(consensus.TransitionError, message) as failure:
        consensus.api_consensus_block_value("minimal", "phase0", missing, block)
    assert failure.value.code == 1


@pytest.mark.parametrize("fork, case", _cases())
def test_consensus_block_value(fork, case):
    # The block production endpoints give the proposer's rewards of the block in Wei.
    for at_slot, block, rewards, _ in _blocks(fork, case):
        value = consensus.api_consensus_block_value("minimal", FORKS[fork], at_slot, block)
        assert value == int(rewards["total"]) * 10**9


# The forks before Electra, whose slashings pay the whistleblower reward of Phase 0.
# They also take up to two attester slashings in a block, where Electra takes one.
BEFORE_ELECTRA = ("phase0", "altair", "bellatrix", "capella", "deneb")

ZERO_SIGNATURE = "0x" + "00" * 96


def _plain_cases() -> list[pytest.ParameterSet]:
    """For each fork, a vendored case whose first block holds no slashing, sanity cases first."""
    order = list(reversed(GROUPS))
    cases = sorted(
        _vendored_cases(), key=lambda item: order.index(f"{item[1].parts[-4]}/{item[1].parts[-3]}")
    )
    chosen: dict[str, Path] = {}
    for fork, case in cases:
        first = case / "blocks_0.ssz_snappy"
        if fork in chosen or not first.exists():
            continue
        body = _json(fork, "SignedBeaconBlock", _read(first))["message"]["body"]
        if not body["proposer_slashings"] and not body["attester_slashings"]:
            chosen[fork] = case
    return [pytest.param(fork, case, id=fork) for fork, case in chosen.items()]


def _whistleblower_reward(fork: str, validator: dict[str, Any]) -> int:
    """What the proposer earns for the slashing of a validator: the whole whistleblower reward."""
    # From Electra the quotient is WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA, as EIP-7251 sets it.
    key = "WHISTLEBLOWER_REWARD_QUOTIENT"
    if fork not in BEFORE_ELECTRA:
        key += "_ELECTRA"
    return int(validator["effective_balance"]) // consensus.preset("minimal")[key]


def _proposer_slashing(message: dict[str, Any], index: str) -> dict[str, Any]:
    """Two headers of one slot by one proposer that differ in their body root."""
    header = {
        "slot": message["slot"],
        "proposer_index": index,
        "parent_root": message["parent_root"],
        "state_root": message["state_root"],
        "body_root": "0x" + "00" * 32,
    }
    other = dict(header, body_root="0x" + "11" * 32)
    return {
        "signed_header_1": {"message": header, "signature": ZERO_SIGNATURE},
        "signed_header_2": {"message": other, "signature": ZERO_SIGNATURE},
    }


def _attester_slashing(indices: list[int]) -> dict[str, Any]:
    """A double vote of some validators: two attestations of one target with different data."""
    checkpoint = {"epoch": "0", "root": "0x" + "00" * 32}
    data = {
        "slot": "0",
        "index": "0",
        "beacon_block_root": "0x" + "00" * 32,
        "source": checkpoint,
        "target": checkpoint,
    }
    other = dict(data, beacon_block_root="0x" + "11" * 32)
    attesting = [str(index) for index in sorted(indices)]
    return {
        "attestation_1": {
            "attesting_indices": attesting,
            "data": data,
            "signature": ZERO_SIGNATURE,
        },
        "attestation_2": {
            "attesting_indices": attesting,
            "data": other,
            "signature": ZERO_SIGNATURE,
        },
    }


def _slashable_others(state: dict[str, Any], proposer: int, count: int) -> list[int]:
    """The first validators other than the proposer that the state can slash."""
    epoch = int(state["slot"]) // consensus.preset("minimal")["SLOTS_PER_EPOCH"]
    return [
        index
        for index, validator in enumerate(state["validators"])
        if index != proposer
        and not validator["slashed"]
        and int(validator["activation_epoch"]) <= epoch < int(validator["withdrawable_epoch"])
    ][:count]


def _rewards_with(
    fork: str, case: Path, proposer_slashings: list[str], attester_slashings: list[list[int]]
) -> tuple[dict[str, Any], dict[str, Any], bytes, bytes]:
    """The block rewards of the first block of a case, with the given slashings in its body."""
    at_slot, block, _, _ = _blocks(fork, case)[0]
    signed = _json(fork, "SignedBeaconBlock", block)
    message = signed["message"]
    message["body"]["proposer_slashings"] = [
        _proposer_slashing(message, index) for index in proposer_slashings
    ]
    message["body"]["attester_slashings"] = [
        _attester_slashing(indices) for indices in attester_slashings
    ]
    data = consensus.api_ssz("minimal", FORKS[fork], "SignedBeaconBlock", signed)
    rewards = consensus.api_block_rewards("minimal", FORKS[fork], at_slot, data)["data"]
    return rewards, _json(fork, "BeaconState", at_slot), at_slot, data


@pytest.mark.parametrize("fork, case", _plain_cases())
def test_proposer_slashing_of_the_proposer(fork, case):
    _, block, _, _ = _blocks(fork, case)[0]
    proposer = _json(fork, "SignedBeaconBlock", block)["message"]["proposer_index"]
    rewards, state, at_slot, data = _rewards_with(fork, case, [proposer], [])
    # The proposer earns the whole whistleblower reward, though the slashing also takes its penalty.
    reward = _whistleblower_reward(fork, state["validators"][int(proposer)])
    assert reward > 0
    assert int(rewards["proposer_slashings"]) == reward
    assert int(rewards["total"]) == sum(int(rewards[part]) for part in PARTS)
    value = consensus.api_consensus_block_value("minimal", FORKS[fork], at_slot, data)
    assert value == int(rewards["total"]) * 10**9


@pytest.mark.parametrize("fork, case", _plain_cases())
def test_attester_slashing_of_the_proposer_and_another(fork, case):
    at_slot, block, _, _ = _blocks(fork, case)[0]
    proposer = int(_json(fork, "SignedBeaconBlock", block)["message"]["proposer_index"])
    (other,) = _slashable_others(_json(fork, "BeaconState", at_slot), proposer, 1)
    rewards, state, _, _ = _rewards_with(fork, case, [], [[proposer, other]])
    # Each validator slashed pays the proposer its reward, and the proposer's penalty is no part.
    validators = state["validators"]
    expected = _whistleblower_reward(fork, validators[proposer])
    expected += _whistleblower_reward(fork, validators[other])
    assert int(rewards["attester_slashings"]) == expected
    assert int(rewards["total"]) == sum(int(rewards[part]) for part in PARTS)


@pytest.mark.parametrize("fork, case", _plain_cases())
def test_validator_slashed_already_in_the_block_earns_nothing_again(fork, case):
    at_slot, block, _, _ = _blocks(fork, case)[0]
    proposer = int(_json(fork, "SignedBeaconBlock", block)["message"]["proposer_index"])
    # A proposer slashing slashes the proposer, then attester slashings name it with others.
    # Before Electra a block takes two attester slashings, and both name the proposer.
    others = _slashable_others(_json(fork, "BeaconState", at_slot), proposer, 2)
    count = 2 if fork in BEFORE_ELECTRA else 1
    attester_slashings = [[proposer, other] for other in others[:count]]
    rewards, state, _, _ = _rewards_with(fork, case, [str(proposer)], attester_slashings)
    validators = state["validators"]
    assert int(rewards["proposer_slashings"]) == _whistleblower_reward(fork, validators[proposer])
    # The attester slashings slash only the others, so the proposer counts once, in its own part.
    assert int(rewards["attester_slashings"]) == sum(
        _whistleblower_reward(fork, validators[other]) for other in others[:count]
    )
