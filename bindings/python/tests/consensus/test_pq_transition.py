"""PQ transitions and slashings on a state upgraded from Heze."""

import struct
import sys
from collections.abc import Callable, Sequence
from functools import cache
from itertools import accumulate
from typing import NamedTuple

import pytest

from ethlib import consensus
from ethlib.networking import snappy
from raising import raises

from .ssz_bytes import container, uint
from .test_fork import FILES
from .test_honest_validator import gloas_state
from .test_operations import header_root, signing_root
from .test_parameters import PRESETS

PRESET = "minimal"
FAR_FUTURE_EPOCH = 2**64 - 1
UINT64_MAX = 2**64 - 1

# The values of the minimal preset and configuration that the tests read.
SLOTS_PER_EPOCH = 8
EPOCHS_PER_SLASHINGS_VECTOR = 64
MAX_SEED_LOOKAHEAD = 4
MIN_VALIDATOR_WITHDRAWABILITY_DELAY = 256
UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY = 2**14
WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA = 4096
MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA = 4096

# The Gloas state after the upgrade case of Gloas: the pinned vectors have no Heze or PQ state.
GLOAS_STATE = FILES / "minimal/gloas/fork/fork/pyspec_tests/fork_base_state/post.ssz_snappy"


def pq_fields(preset: str) -> list[tuple[str, int | None]]:
    """The sizes of the fields of a PQ state in a preset, up to the window of payload committees.

    A variable field has the size None.

    PQ keeps no Eth1 data, which Heze dropped, and no sync committee.
    """
    values = consensus.preset(preset)
    roots, epoch = values["SLOTS_PER_HISTORICAL_ROOT"], values["SLOTS_PER_EPOCH"]
    lookahead = values["MIN_SEED_LOOKAHEAD"]
    return [
        ("genesis_time", 8),
        ("genesis_validators_root", 32),
        ("slot", 8),
        ("fork", 16),
        ("latest_block_header", 112),
        ("block_roots", roots * 32),
        ("state_roots", roots * 32),
        ("historical_roots", None),
        ("validators", None),
        ("balances", None),
        ("randao_mixes", values["EPOCHS_PER_HISTORICAL_VECTOR"] * 32),
        ("slashings", values["EPOCHS_PER_SLASHINGS_VECTOR"] * 8),
        ("previous_epoch_participation", None),
        ("current_epoch_participation", None),
        ("justification_bits", 1),
        ("previous_justified_checkpoint", 40),
        ("current_justified_checkpoint", 40),
        ("finalized_checkpoint", 40),
        ("inactivity_scores", None),
        ("latest_block_hash", 32),
        ("next_withdrawal_index", 8),
        ("next_withdrawal_validator_index", 8),
        ("historical_summaries", None),
        ("deposit_balance_to_consume", 8),
        ("exit_balance_to_consume", 8),
        ("earliest_exit_epoch", 8),
        ("consolidation_balance_to_consume", 8),
        ("earliest_consolidation_epoch", 8),
        ("pending_deposits", None),
        ("pending_partial_withdrawals", None),
        ("pending_consolidations", None),
        ("proposer_lookahead", (lookahead + 1) * epoch * 8),
        ("builders", None),
        ("next_withdrawal_builder_index", 8),
        ("execution_payload_availability", roots // 8),
        # A payment holds a weight, a withdrawal of 36 bytes and a proposer index.
        ("builder_pending_payments", 2 * epoch * 52),
        ("builder_pending_withdrawals", None),
        ("latest_execution_payload_bid", None),
        ("payload_expected_withdrawals", None),
        ("ptc_window", (lookahead + 2) * epoch * values["PTC_SIZE_PQ"] * 8),
    ]


def positions(fields: Sequence[tuple[str, int | None]]) -> dict[str, int]:
    """The position of each field in the fixed part of a state, where a variable field is an offset.

    The fields after the last one do not move these positions, so the list may stop at any field.
    """
    # The running sums have one more entry, the end of the last field, which no name takes.
    return dict(
        zip(
            (name for name, _ in fields),
            accumulate((4 if size is None else size for _, size in fields), initial=0),
            strict=False,
        )
    )


POSITIONS = positions(pq_fields(PRESET))


# A validator at PQ:
# - the leanXMSS key and the VRF root, 40 bytes each, then the 32-byte withdrawal credentials;
# - the effective balance, then the slashed flag;
# - four epochs, the exit and withdrawable epochs last.
VALIDATOR_SIZE = 2 * 40 + 32 + 8 + 1 + 4 * 8
EFFECTIVE_BALANCE_OFFSET = 2 * 40 + 32
SLASHED_OFFSET = EFFECTIVE_BALANCE_OFFSET + 8
EXIT_EPOCH_OFFSET = SLASHED_OFFSET + 1 + 2 * 8

# The validators that both votes hold, and so the validators that the slashing names.
INDICES = (0, 1, 2, 3)


class Validator(NamedTuple):
    """The fields of a PQ validator that these tests read."""

    effective_balance: int
    slashed: bool
    exit_epoch: int
    withdrawable_epoch: int


class State(NamedTuple):
    """The fields of a PQ state that these tests read."""

    slot: int
    fork: tuple[bytes, bytes, int]
    validators: tuple[Validator, ...]
    balances: tuple[int, ...]
    slashings: tuple[int, ...]
    earliest_exit_epoch: int
    proposer_index: int


def _field(data: bytes, name: str, size: int) -> bytes:
    """The bytes of a field of fixed size."""
    return data[POSITIONS[name] : POSITIONS[name] + size]


def _offset(data: bytes, name: str) -> int:
    """The offset of a variable field."""
    return uint(_field(data, name, 4))


def _validator(record: bytes) -> Validator:
    """The fields of the SSZ bytes of a PQ validator that these tests read."""
    return Validator(
        effective_balance=uint(record[EFFECTIVE_BALANCE_OFFSET:SLASHED_OFFSET]),
        slashed=record[SLASHED_OFFSET] == 1,
        exit_epoch=uint(record[EXIT_EPOCH_OFFSET : EXIT_EPOCH_OFFSET + 8]),
        withdrawable_epoch=uint(record[EXIT_EPOCH_OFFSET + 8 : EXIT_EPOCH_OFFSET + 16]),
    )


def read_state(data: bytes) -> State:
    """The fields of the SSZ bytes of a PQ state that these tests read."""
    registry = data[_offset(data, "validators") : _offset(data, "balances")]
    balances = data[_offset(data, "balances") : _offset(data, "previous_epoch_participation")]
    participation = data[
        _offset(data, "previous_epoch_participation") : _offset(data, "current_epoch_participation")
    ]
    # Each list has one entry per validator, so a field read at a wrong place fails here.
    assert len(registry) % VALIDATOR_SIZE == 0
    assert len(registry) // VALIDATOR_SIZE == len(balances) // 8 == len(participation)
    slot = uint(_field(data, "slot", 8))
    fork = _field(data, "fork", 16)
    slashings = _field(data, "slashings", EPOCHS_PER_SLASHINGS_VECTOR * 8)
    # From Fulu the proposer of a slot is its entry in the lookahead of the current epoch.
    proposer_at = POSITIONS["proposer_lookahead"] + 8 * (slot % SLOTS_PER_EPOCH)
    return State(
        slot=slot,
        fork=(fork[:4], fork[4:8], uint(fork[8:])),
        validators=tuple(
            _validator(registry[i : i + VALIDATOR_SIZE])
            for i in range(0, len(registry), VALIDATOR_SIZE)
        ),
        balances=tuple(uint(balances[i : i + 8]) for i in range(0, len(balances), 8)),
        slashings=tuple(uint(slashings[i : i + 8]) for i in range(0, len(slashings), 8)),
        earliest_exit_epoch=uint(_field(data, "earliest_exit_epoch", 8)),
        proposer_index=uint(data[proposer_at : proposer_at + 8]),
    )


def with_epochs(data: bytes, epochs: dict[int, tuple[int, int]]) -> bytes:
    """The state with the exit and withdrawable epochs of these validators replaced."""
    state = bytearray(data)
    for index, (exit_epoch, withdrawable_epoch) in epochs.items():
        at = _offset(data, "validators") + index * VALIDATOR_SIZE + EXIT_EPOCH_OFFSET
        state[at : at + 16] = struct.pack("<QQ", exit_epoch, withdrawable_epoch)
    return bytes(state)


def attestation_data(slot: int, block_root: bytes, target_epoch: int) -> bytes:
    """Attestation data at a slot with this head, a source at epoch 0 and a target at this epoch."""
    # Both checkpoints have the zero root.
    source = struct.pack("<Q", 0) + bytes(32)
    target = struct.pack("<Q", target_epoch) + bytes(32)
    return struct.pack("<QQ", slot, 0) + block_root + source + target


def indexed_attestation(indices: tuple[int, ...], data: bytes) -> bytes:
    """A PQ indexed attestation with an empty proof."""
    return container(
        [("attesting_indices", None), ("data", 128), ("proof", None)],
        {"attesting_indices": b"".join(struct.pack("<Q", i) for i in indices), "data": data},
    )


def attester_slashing(slot: int, target_epoch: int, heads: tuple[bytes, bytes]) -> bytes:
    """An attester slashing of the validators of INDICES, for two votes with these heads."""
    first, second = (
        indexed_attestation(INDICES, attestation_data(slot, head, target_epoch)) for head in heads
    )
    return container(
        [("attestation_1", None), ("attestation_2", None)],
        {"attestation_1": first, "attestation_2": second},
    )


def fork_version(key: str) -> bytes:
    """The fork version of a key of the minimal configuration, written as 0x and hex there."""
    version = consensus.config(PRESET)[key]
    assert isinstance(version, str)
    return bytes.fromhex(version.removeprefix("0x"))


@pytest.fixture(scope="module")
def heze_state() -> bytes:
    """A Heze state, upgraded from the pinned Gloas state."""
    gloas = snappy.decompress(GLOAS_STATE.read_bytes())
    return consensus.upgrade_state(PRESET, "hegota", gloas)


@pytest.fixture(scope="module")
def pq_state(heze_state: bytes) -> bytes:
    """A PQ state, upgraded from the Heze state."""
    return consensus.upgrade_state(PRESET, "pq", heze_state)


@pytest.fixture(scope="module")
def active_pq_state(pq_state: bytes) -> bytes:
    """The PQ state with every validator active, as if each had registered its PQ keys at Heze."""
    count = len(read_state(pq_state).validators)
    unset = (FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH)
    return with_epochs(pq_state, dict.fromkeys(range(count), unset))


def test_upgrade_to_pq_sets_the_fork(pq_state: bytes) -> None:
    state = read_state(pq_state)
    epoch = state.slot // SLOTS_PER_EPOCH
    assert state.fork == (fork_version("HEZE_FORK_VERSION"), fork_version("PQ_FORK_VERSION"), epoch)


def test_upgrade_to_pq_exits_the_unregistered_validators(pq_state: bytes) -> None:
    # No validator of the Gloas state registered its PQ keys, so each exits at the fork epoch.
    state = read_state(pq_state)
    epoch = state.slot // SLOTS_PER_EPOCH
    withdrawable = epoch + UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY
    assert {(v.exit_epoch, v.withdrawable_epoch) for v in state.validators} == {
        (epoch, withdrawable)
    }


# With the checks off, the target epoch only picks a domain, which must be computed without failing.
@pytest.mark.parametrize("target_epoch", [2**29, 2**53, UINT64_MAX], ids=["2^29", "2^53", "2^64-1"])
def test_double_vote_at_target_epoch(pq_state: bytes, target_epoch: int) -> None:
    epoch = read_state(pq_state).slot // SLOTS_PER_EPOCH
    # The four validators cover each way the withdrawable epoch is set:
    # - validators 0 and 1 have not started to exit, as if they had registered at Heze;
    # - validator 2 is withdrawable at the next epoch, so the slashings vector sets its epoch;
    # - validator 3 keeps the epochs that the upgrade gave it.
    pre_bytes = with_epochs(
        pq_state,
        {
            0: (FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH),
            1: (FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH),
            2: (epoch, epoch + 1),
        },
    )
    pre = read_state(pre_bytes)
    proposer = pre.proposer_index
    # The proposer is not slashed, so it pays no penalty.
    assert proposer not in INDICES
    slashing = attester_slashing(pre.slot, target_epoch, (b"\x01" * 32, b"\x02" * 32))
    # This case supplies no aggregate proof, so it disables signature checks.
    post = read_state(
        consensus.process_operation(
            PRESET, "pq", "attester_slashing", pre_bytes, slashing, verify=False
        )
    )
    for index in INDICES:
        before, after = pre.validators[index], post.validators[index]
        assert after.slashed
        if before.exit_epoch == FAR_FUTURE_EPOCH:
            # The two exits fit in the churn of one epoch, at least 64 ETH.
            assert after.exit_epoch == epoch + 1 + MAX_SEED_LOOKAHEAD
            exit_withdrawable = after.exit_epoch + MIN_VALIDATOR_WITHDRAWABILITY_DELAY
        else:
            assert after.exit_epoch == before.exit_epoch
            exit_withdrawable = before.withdrawable_epoch
        expected = max(exit_withdrawable, epoch + EPOCHS_PER_SLASHINGS_VECTOR)
        assert after.withdrawable_epoch == expected
        penalty = before.effective_balance // MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA
        assert post.balances[index] == pre.balances[index] - penalty
    # The exits of validators 0 and 1 move the earliest exit epoch to theirs.
    assert post.earliest_exit_epoch == epoch + 1 + MAX_SEED_LOOKAHEAD
    # The vector sets the withdrawable epoch of validator 2.
    assert post.validators[2].withdrawable_epoch == epoch + EPOCHS_PER_SLASHINGS_VECTOR
    # The proposer is also the whistleblower, so it takes the whole reward of each slashing.
    #
    # The export takes no separate whistleblower, so the split of the reward is not seen here.
    reward = sum(
        pre.validators[i].effective_balance // WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA
        for i in INDICES
    )
    assert post.balances[proposer] == pre.balances[proposer] + reward
    # The slashed balances count toward the slashings of the epoch.
    slashed = sum(pre.validators[i].effective_balance for i in INDICES)
    position = epoch % EPOCHS_PER_SLASHINGS_VECTOR
    assert post.slashings[position] == pre.slashings[position] + slashed
    # No other validator or balance changes.
    others = set(range(len(pre.validators))) - {*INDICES, proposer}
    assert all(post.validators[i] == pre.validators[i] for i in others)
    assert all(post.balances[i] == pre.balances[i] for i in others)


@pytest.mark.skipif(sys.version_info < (3, 11), reason="py-lean-pq requires Python 3.11 or later")
def test_proposer_slashing_checks_the_leaf_in_the_signature(active_pq_state: bytes) -> None:
    """A header verifies at another leaf only with a signature made there."""
    import py_lean_pq

    # Give validator zero a test key with leaves 0 through 1023.
    key = py_lean_pq.XmssSecretKey.from_seed_pruned(bytes(32), 0, 1023)
    start = _offset(active_pq_state, "validators")
    pre = active_pq_state[:start] + key.public_key + active_pq_state[start + 40 :]
    slot = read_state(pre).slot
    # The headers name the same slot and proposer and differ in the body root.
    first = slot.to_bytes(8, "little") + bytes(8 + 3 * 32)
    second = first[:-1] + b"\x01"

    def root(header: bytes) -> bytes:
        return signing_root(pre, header_root(header), domain_type=0, epoch=slot // SLOTS_PER_EPOCH)

    # Each signing root takes eight zero bytes of padding. Use a fresh leaf for each signature.
    message = root(first) + bytes(8)
    original = key.sign(message, 1)
    other = key.sign(root(second) + bytes(8), 2)
    signed = key.sign(message, 1023)
    assert original[:4] == b"\x00\x00\x00\x01"
    assert signed[:4] == b"\x00\x00\x03\xff"

    def process(signature: bytes) -> bytes:
        operation = first + signature + second + other
        return consensus.process_operation(PRESET, "pq", "proposer_slashing", pre, operation)

    post = process(original)
    assert read_state(post).validators[0].slashed
    assert process(signed) == post
    # Check the index, randomizer, first chain value and first node of the authentication path.
    error = f"EthLib.Consensus.TransitionError.invalidHeaderSignature 0 0x{root(first).hex()}"
    for at in (3, 4, 4 + 20, 4 + 20 + 80 * 20):
        changed = original[:at] + bytes([original[at] ^ 1]) + original[at + 1 :]
        with raises(consensus.TransitionError, error) as info:
            process(changed)
        assert info.value.code == 14


def test_double_vote_with_the_checks_on(pq_state: bytes) -> None:
    slashing = attester_slashing(read_state(pq_state).slot, 0, (b"\x01" * 32, b"\x02" * 32))
    # The proof of each indexed attestation is empty.
    if sys.version_info >= (3, 11):
        with raises(
            consensus.TransitionError,
            "EthLib.Consensus.TransitionError.invalidIndexedAttestation 1",
        ) as error:
            consensus.process_operation(PRESET, "pq", "attester_slashing", pq_state, slashing)
        assert error.value.code == 16
    else:
        with raises(
            ModuleNotFoundError,
            "PQ aggregate verification requires Python 3.11 or later and the ethlib[pq] extra",
        ):
            consensus.process_operation(PRESET, "pq", "attester_slashing", pq_state, slashing)
    unchecked = consensus.process_operation(
        PRESET, "pq", "attester_slashing", pq_state, slashing, verify=False
    )
    assert read_state(unchecked).validators[INDICES[0]].slashed


def test_equal_votes_are_not_slashable(pq_state: bytes) -> None:
    slot = read_state(pq_state).slot
    slashing = attester_slashing(slot, UINT64_MAX, (b"\x01" * 32, b"\x01" * 32))
    # The error names the source and target epochs of each vote, read as 64-bit integers.
    message = f"EthLib.Consensus.TransitionError.notSlashableData 0 {UINT64_MAX} 0 {UINT64_MAX}"
    with raises(consensus.TransitionError, message) as error:
        consensus.process_operation(
            PRESET, "pq", "attester_slashing", pq_state, slashing, verify=False
        )
    assert error.value.code == 15


# The operations of the blocks of Heze that a PQ block no longer holds, each with its size at Heze.
#
# From PQ a voluntary exit is an execution request, not a block operation.
DROPPED_AT_PQ = {
    "voluntary_exit": 112,
    "voluntary_exit_churn": 112,
    "sync_aggregate": 100,
    "bls_to_execution_change": 172,
    "payload_attestation": 140,
    "validator_pq_registration_request": 150,
    "builder_pq_registration_request": 108,
}


@pytest.mark.parametrize("handler", DROPPED_AT_PQ)
def test_no_dropped_operation_at_pq(pq_state: bytes, handler: str) -> None:
    with raises(consensus.TransitionError, f"no operation {handler} at pq") as error:
        consensus.process_operation(PRESET, "pq", handler, pq_state, b"")
    assert error.value.code == 0


@pytest.mark.parametrize("handler", DROPPED_AT_PQ)
def test_dropped_operations_are_read_at_heze(heze_state: bytes, handler: str) -> None:
    # The operation is read at Heze, so empty bytes fail to decode instead.
    message = f"input rejected: EthLib.Serialization.Ssz.Err.scope {DROPPED_AT_PQ[handler]} 0"
    with raises(consensus.TransitionError, message) as error:
        consensus.process_operation(PRESET, "hegota", handler, heze_state, b"")
    assert error.value.code == 0


def test_an_epoch_of_slots_at_pq(active_pq_state: bytes) -> None:
    # The next epoch runs the epoch transition of PQ, which needs active validators.
    after = consensus.process_slots(PRESET, "pq", active_pq_state, SLOTS_PER_EPOCH)
    assert read_state(after).slot == read_state(active_pq_state).slot + SLOTS_PER_EPOCH


def test_aggregation_committee_window_runs_at_pq(active_pq_state: bytes) -> None:
    # The upgrade leaves the window empty, so the step writes it, and no field read here.
    after = consensus.process_epoch(PRESET, "pq", "aggregation_committee_window", active_pq_state)
    assert after != active_pq_state
    assert read_state(after) == read_state(active_pq_state)


# The first epoch at which a window step fails.
#
# The epoch that the step draws, two later, ends at slot 2^64 - 1.
#
# The slot after that epoch does not fit in 64 bits.
FIRST_FAILING_EPOCH = 2**64 // SLOTS_PER_EPOCH - 3


def at_slot(data: bytes, slot: int) -> bytes:
    """The state with its slot replaced; the slot follows the genesis time and root."""
    return data[:40] + struct.pack("<Q", slot) + data[48:]


@pytest.mark.parametrize("handler", ["ptc_window", "aggregation_committee_window"])
def test_window_step_needs_the_end_of_the_drawn_epoch(active_pq_state: bytes, handler: str) -> None:
    # One epoch earlier, the drawn epoch ends 8 slots below 2^64, so the step runs.
    before = at_slot(active_pq_state, (FIRST_FAILING_EPOCH - 1) * SLOTS_PER_EPOCH)
    consensus.process_epoch(PRESET, "pq", handler, before)
    edge = at_slot(active_pq_state, FIRST_FAILING_EPOCH * SLOTS_PER_EPOCH)
    message = (
        "EthLib.Consensus.TransitionError.accessor "
        "(EthLib.Consensus.AccessorError.arith (EthLib.Base.ArithError.overflow))"
    )
    with raises(consensus.TransitionError, message) as error:
        consensus.process_epoch(PRESET, "pq", handler, edge)
    assert error.value.code == 1


def test_no_sync_committee_updates_at_pq(pq_state: bytes) -> None:
    with raises(consensus.TransitionError, "no epoch step sync_committee_updates at pq") as error:
        consensus.process_epoch(PRESET, "pq", "sync_committee_updates", pq_state)
    assert error.value.code == 0


# Each export that runs a signed block, called with an empty PQ block.
BLOCK_CALLS: dict[str, Callable[[bytes, bytes], bytes]] = {
    "state_transition": lambda heze, pq: consensus.state_transition(PRESET, "pq", pq, b""),
    "state_transitions": lambda heze, pq: consensus.state_transitions(PRESET, "pq", pq, [b""]),
    "state_transition_across": lambda heze, pq: consensus.state_transition_across(
        PRESET, "hegota", heze, "pq", b""
    ),
    "state_transitions_across": lambda heze, pq: consensus.state_transitions_across(
        PRESET, "hegota", heze, ["pq"], [b""]
    ),
}


@pytest.mark.parametrize("export", sorted(BLOCK_CALLS))
def test_block_exports_read_a_pq_block(heze_state: bytes, pq_state: bytes, export: str) -> None:
    # A signed block has a fixed part of 2268 bytes at PQ and 100 at Heze: the PQ form was read.
    message = "input rejected: EthLib.Serialization.Ssz.Err.scopeTooSmall 2268 0"
    with raises(consensus.TransitionError, message) as error:
        BLOCK_CALLS[export](heze_state, pq_state)
    assert error.value.code == 0


def tag(row: int, seat: int) -> int:
    """A distinct validator index for each seat of each row of the tagged window."""
    return 2**16 * row + seat


def window_rows(preset: str) -> int:
    """The number of rows of the window: the committees of the previous, current and next epochs."""
    values = consensus.preset(preset)
    return (values["MIN_SEED_LOOKAHEAD"] + 2) * values["SLOTS_PER_EPOCH"]


def heze_window_start(preset: str) -> int:
    """Where the window starts in a Heze state.

    Before it, a Heze state holds the fields of a PQ state and the two sync committees.
    """
    committee = consensus.preset(preset)["SYNC_COMMITTEE_SIZE"] * 48 + 48
    return positions(pq_fields(preset))["ptc_window"] + 2 * committee


@cache
def tagged_heze_state(preset: str) -> bytes:
    """A Heze state with the tagged window.

    The minimal state comes from the pinned Gloas state.

    The mainnet one is the Altair state of the honest validator tests, upgraded fork by fork.
    """
    match preset:
        case "minimal":
            gloas = snappy.decompress(GLOAS_STATE.read_bytes())
        case "mainnet":
            gloas = gloas_state(64, 0)
        case _:
            raise ValueError(f"no Gloas state for the preset {preset!r}")
    heze = consensus.upgrade_state(preset, "hegota", gloas)
    document = consensus.api_json(preset, "hegota", "BeaconState", heze)
    members = consensus.preset(preset)["PTC_SIZE"]
    document["ptc_window"] = [
        [str(tag(row, seat)) for seat in range(members)] for row in range(window_rows(preset))
    ]
    state = consensus.api_ssz(preset, "hegota", "BeaconState", document)
    # The tests read and cut rows from this position, every 8 * PTC_SIZE bytes.
    start = heze_window_start(preset)
    window = b"".join(
        struct.pack("<Q", tag(row, seat))
        for row in range(window_rows(preset))
        for seat in range(members)
    )
    assert state[start : start + len(window)] == window
    return state


@pytest.mark.parametrize("preset", PRESETS)
def test_upgrade_to_pq_keeps_the_first_ptc_members(preset: str) -> None:
    members = consensus.preset(preset)["PTC_SIZE_PQ"]
    post = consensus.upgrade_state(preset, "pq", tagged_heze_state(preset))
    start = positions(pq_fields(preset))["ptc_window"]
    rows = [
        list(struct.unpack_from(f"<{members}Q", post, start + 8 * members * row))
        for row in range(window_rows(preset))
    ]
    # Each committee keeps its own first PTC_SIZE_PQ members, in order.
    assert rows == [
        [tag(row, seat) for seat in range(members)] for row in range(window_rows(preset))
    ]


@pytest.mark.parametrize("preset", PRESETS)
def test_short_ptc_row_is_rejected_at_decode(preset: str) -> None:
    # This checks the SSZ codec, not the cut: a Heze committee has PTC_SIZE members, a fixed width.
    #
    # So the cut never sees a short committee, and its only failure is PTC_SIZE_PQ above PTC_SIZE.
    #
    # The 8 missing bytes move the two offsets after the window onto data, which is out of order.
    members = consensus.preset(preset)["PTC_SIZE"]
    good = tagged_heze_state(preset)
    row = heze_window_start(preset) + 5 * 8 * members
    short = good[: row + 8 * (members - 1)] + good[row + 8 * members :]
    # The untouched state upgrades, so only the missing member makes the call fail.
    consensus.upgrade_state(preset, "pq", good)
    message = "input rejected: EthLib.Serialization.Ssz.Err.offsetUnordered 2815685015 2497156913"
    with raises(consensus.TransitionError, message) as error:
        consensus.upgrade_state(preset, "pq", short)
    assert error.value.code == 0
