"""The PQ fork of EthLib against the vectors of the consensus-specs pq branch."""

import hashlib
import inspect
import sys
from collections import Counter
from collections.abc import Callable
from pathlib import Path
from typing import Any, NamedTuple, TypeAlias, TypeVar

import pytest

import yaml_values
from ethlib import JsonValue, consensus
from ethlib.consensus import _aggregate
from ethlib.errors import SszError
from ethlib.networking import snappy
from json_values import as_int, as_list, as_object, as_str
from raising import raises, raises_shape

from . import (
    pyspec_stark,
    rejections,
    test_fork_choice as fork_choice,
    test_gossip_validation as gossip,
)
from .test_data_column import replacements
from .test_gossip_validation import gossip_meta
from .test_operations import header_root, signing_root, u64
from .test_ssz_static import check_past_limit, is_past_limit

FILES = Path(__file__).resolve().parents[4] / "tests" / "consensus" / "pq"

# The number of cases of each preset, runner and handler.
COUNTS = {
    ("minimal", "epoch_processing", "aggregation_committee_window"): 2,
    ("minimal", "epoch_processing", "builder_pending_payments"): 7,
    ("minimal", "epoch_processing", "effective_balance_updates"): 2,
    ("minimal", "epoch_processing", "historical_summaries_update"): 1,
    ("minimal", "epoch_processing", "inactivity_updates"): 21,
    ("minimal", "epoch_processing", "justification_and_finalization"): 10,
    ("minimal", "epoch_processing", "participation_flag_updates"): 12,
    ("minimal", "epoch_processing", "pending_consolidations"): 13,
    ("minimal", "epoch_processing", "pending_deposits"): 46,
    ("minimal", "epoch_processing", "pending_deposits_churn"): 4,
    ("minimal", "epoch_processing", "preregistration_expiry"): 6,
    ("minimal", "epoch_processing", "proposer_lookahead"): 4,
    ("minimal", "epoch_processing", "ptc_window"): 1,
    ("minimal", "epoch_processing", "randao_mixes_reset"): 1,
    ("minimal", "epoch_processing", "registry_updates"): 23,
    ("minimal", "epoch_processing", "rewards_and_penalties"): 15,
    ("minimal", "epoch_processing", "slashings"): 5,
    ("minimal", "epoch_processing", "slashings_reset"): 1,
    ("minimal", "finality", "finality"): 5,
    ("minimal", "fork", "fork"): 16,
    ("minimal", "fast_confirmation", "basic"): 3,
    ("minimal", "fast_confirmation", "current_epoch"): 22,
    ("minimal", "fast_confirmation", "empty_slots"): 5,
    ("minimal", "fast_confirmation", "ffg"): 4,
    ("minimal", "fast_confirmation", "is_one_confirmed"): 21,
    ("minimal", "fast_confirmation", "previous_epoch"): 84,
    ("minimal", "fast_confirmation", "reconfirmation"): 2,
    ("minimal", "fast_confirmation", "restart_gu"): 2,
    ("minimal", "fast_confirmation", "revert_finality"): 6,
    ("minimal", "fast_confirmation", "variables"): 8,
    ("minimal", "fork_choice", "ex_ante"): 3,
    ("minimal", "fork_choice", "filter_node_tree_variants"): 1,
    ("minimal", "fork_choice", "get_head"): 12,
    ("minimal", "fork_choice", "get_parent_payload_status"): 1,
    ("minimal", "fork_choice", "on_attestation"): 5,
    ("minimal", "fork_choice", "on_block"): 24,
    ("minimal", "fork_choice", "on_execution_payload_envelope"): 15,
    ("minimal", "fork_choice", "on_payload_attestation_message"): 6,
    ("minimal", "fork_choice", "payload_data_availability"): 3,
    ("minimal", "fork_choice", "payload_timeliness"): 3,
    ("minimal", "fork_choice", "reorg"): 3,
    ("minimal", "fork_choice", "should_apply_proposer_boost"): 4,
    ("minimal", "fork_choice", "withholding"): 2,
    ("minimal", "networking", "gossip_attester_slashing"): 18,
    ("minimal", "networking", "gossip_beacon_aggregate_and_proof"): 39,
    ("minimal", "networking", "gossip_beacon_attestation"): 30,
    ("minimal", "networking", "gossip_beacon_block"): 32,
    ("minimal", "networking", "gossip_data_column_sidecar"): 12,
    ("minimal", "networking", "gossip_execution_payload_bid"): 49,
    ("minimal", "networking", "gossip_execution_payload_envelope"): 29,
    ("minimal", "networking", "gossip_partial_data_column_sidecar"): 7,
    ("minimal", "networking", "gossip_payload_attestation_message"): 13,
    ("minimal", "networking", "gossip_proposer_preferences"): 25,
    ("minimal", "networking", "gossip_proposer_slashing"): 9,
    ("minimal", "operations", "attestation"): 65,
    ("minimal", "operations", "attester_slashing"): 33,
    ("minimal", "operations", "block_header"): 6,
    ("minimal", "operations", "builder_deposit_request"): 32,
    ("minimal", "operations", "builder_exit_request"): 9,
    ("minimal", "operations", "builder_preregistration_request"): 8,
    ("minimal", "operations", "consolidation_request"): 40,
    ("minimal", "operations", "deposit_request"): 21,
    ("minimal", "operations", "execution_payload_bid"): 19,
    ("minimal", "operations", "parent_execution_payload"): 27,
    ("minimal", "operations", "proposer_slashing"): 39,
    ("minimal", "operations", "randao"): 2,
    ("minimal", "operations", "validator_preregistration_request"): 6,
    ("minimal", "operations", "voluntary_exit_request"): 7,
    ("minimal", "operations", "withdrawal_request"): 33,
    ("minimal", "operations", "withdrawals"): 86,
    ("minimal", "random", "random"): 16,
    ("minimal", "rewards", "basic"): 11,
    ("minimal", "rewards", "inactivity_scores"): 12,
    ("minimal", "rewards", "leak"): 13,
    ("minimal", "rewards", "random"): 10,
    ("minimal", "sanity", "blocks"): 65,
    ("minimal", "sanity", "slots"): 17,
    ("minimal", "transition", "core"): 3,
    ("mainnet", "epoch_processing", "aggregation_committee_window"): 1,
    ("mainnet", "epoch_processing", "builder_pending_payments"): 1,
    ("mainnet", "epoch_processing", "effective_balance_updates"): 1,
    ("mainnet", "epoch_processing", "historical_summaries_update"): 1,
    ("mainnet", "epoch_processing", "inactivity_updates"): 1,
    ("mainnet", "epoch_processing", "justification_and_finalization"): 1,
    ("mainnet", "epoch_processing", "participation_flag_updates"): 1,
    ("mainnet", "epoch_processing", "pending_consolidations"): 1,
    ("mainnet", "epoch_processing", "pending_deposits"): 1,
    ("mainnet", "epoch_processing", "pending_deposits_churn"): 1,
    ("mainnet", "epoch_processing", "preregistration_expiry"): 1,
    ("mainnet", "epoch_processing", "proposer_lookahead"): 1,
    ("mainnet", "epoch_processing", "ptc_window"): 1,
    ("mainnet", "epoch_processing", "randao_mixes_reset"): 1,
    ("mainnet", "epoch_processing", "registry_updates"): 1,
    ("mainnet", "epoch_processing", "rewards_and_penalties"): 1,
    ("mainnet", "epoch_processing", "slashings"): 1,
    ("mainnet", "epoch_processing", "slashings_reset"): 1,
    ("mainnet", "finality", "finality"): 1,
    ("mainnet", "fork", "fork"): 1,
    ("mainnet", "networking", "gossip_attester_slashing"): 1,
    ("mainnet", "operations", "attestation"): 1,
    ("mainnet", "operations", "attester_slashing"): 1,
    ("mainnet", "operations", "block_header"): 1,
    ("mainnet", "operations", "builder_deposit_request"): 1,
    ("mainnet", "operations", "builder_exit_request"): 1,
    ("mainnet", "operations", "builder_preregistration_request"): 1,
    ("mainnet", "operations", "consolidation_request"): 1,
    ("mainnet", "operations", "deposit_request"): 1,
    ("mainnet", "operations", "execution_payload_bid"): 1,
    ("mainnet", "operations", "parent_execution_payload"): 1,
    ("mainnet", "operations", "proposer_slashing"): 1,
    ("mainnet", "operations", "randao"): 1,
    ("mainnet", "operations", "validator_preregistration_request"): 1,
    ("mainnet", "operations", "voluntary_exit_request"): 1,
    ("mainnet", "operations", "withdrawal_request"): 1,
    ("mainnet", "operations", "withdrawals"): 1,
    ("mainnet", "random", "random"): 1,
    ("mainnet", "rewards", "basic"): 1,
    ("mainnet", "rewards", "inactivity_scores"): 1,
    ("mainnet", "rewards", "leak"): 1,
    ("mainnet", "rewards", "random"): 1,
    ("mainnet", "sanity", "blocks"): 1,
    ("mainnet", "sanity", "slots"): 1,
    ("mainnet", "transition", "core"): 1,
}

# The static SSZ suites of each preset: each holds one case of each of the 62 containers of PQ.
# The mainnet preset keeps the random suite only.
SSZ_STATIC_SUITES = {
    "minimal": (
        "ssz_lengthy",
        "ssz_max",
        "ssz_nil",
        "ssz_one",
        "ssz_random",
        "ssz_random_chaos",
        "ssz_zero",
    ),
    "mainnet": ("ssz_random",),
}
SSZ_STATIC_CONTAINERS = 62

# The number of container fields whose cases of the suite `ssz_limit` the vectors keep, by preset.
SSZ_LIMIT_LISTS = {"minimal": 25, "mainnet": 0}

# The file of the operation of a handler, when it is not named after the handler.
OPERATION_FILES = {"parent_execution_payload": "block", "randao": "body", "block_header": "block"}

# The kinds of deltas that a rewards case can hold from Altair on.
DELTAS = ("source_deltas", "target_deltas", "head_deltas", "inactivity_penalty_deltas")


# The attester slashings whose proof is invalid, each with the attestation whose proof fails first.
# An attestation without its signature has no valid proof.
# So do the attestations whose indices changed after the signing.
STARK_SLASHINGS = (
    ("att1_bad_extra_index", 1),
    ("att1_bad_replaced_index", 1),
    ("att2_bad_extra_index", 2),
    ("att2_bad_replaced_index", 2),
    ("incorrect_sig_1", 1),
    ("incorrect_sig_1_and_2", 1),
    ("incorrect_sig_2", 2),
)


class Rejection(NamedTuple):
    """The message and the code of the error with which EthLib rejects a case."""

    message: str
    code: int


# The rejection of some cases without a post state, checked to the message.
# Every other case without a post state is checked against the exception of the source.
REJECTIONS = {
    # The first PQ block adds a voluntary exit to the requests of its parent, a Heze payload.
    # Heze requests hold no voluntary exits, and the error counts the requests that only PQ holds.
    "minimal/transition/core/transition_full_last_pre_fork_payload_with_voluntary_exit": Rejection(
        "EthLib.Consensus.TransitionError.preForkParentPqRequests 1", 92
    ),
    # The reveal is the VRF reveal of another validator than the proposer.
    "minimal/operations/randao/invalid_randao_reveal_of_other_validator": Rejection(
        "EthLib.Consensus.TransitionError.invalidRandaoReveal 14 0", 8
    ),
    # A block without attestations must carry the empty proof, and this one carries one byte.
    "minimal/sanity/blocks/invalid_proof_without_attestations": Rejection(
        "EthLib.Consensus.TransitionError.invalidStarkProof 0", 91
    ),
    # The proof of an attestation does not hold the signatures of its keys, in the stand-in's form.
    # Its attester was added or replaced after the signing, or its signature is of another message.
    **{
        f"minimal/operations/attester_slashing/invalid_{name}": Rejection(
            f"EthLib.Consensus.TransitionError.invalidIndexedAttestation {attestation}", 16
        )
        for name, attestation in STARK_SLASHINGS
    },
    # The test of the source catches the `ValueError` of this overflow, which no other case catches.
    # The step aborts, and so does the whole epoch transition.
    "minimal/epoch_processing/registry_updates/invalid_large_withdrawable_epoch": Rejection(
        "EthLib.Consensus.TransitionError.accessor "
        "(EthLib.Consensus.AccessorError.arith (EthLib.Base.ArithError.overflow))",
        1,
    ),
}

# The cases that carry an invalid STARK proof.
# The source proves signatures with a stand-in for a STARK, which these proofs break.
# The tests of the cases run that stand-in, from `pyspec_stark`, in place of a STARK verifier.
STARK_GOSSIP = (
    "minimal/networking/gossip_attester_slashing/gossip_attester_slashing__reject_invalid_stark_1",
    "minimal/networking/gossip_attester_slashing/"
    "gossip_attester_slashing__reject_invalid_stark_1_before_stark_2",
    "minimal/networking/gossip_attester_slashing/gossip_attester_slashing__reject_invalid_stark_2",
)
STARK_OPERATIONS = tuple(
    f"minimal/operations/attester_slashing/invalid_{name}" for name, _ in STARK_SLASHINGS
)


# A run of a block operation: the export of the package, or its stand-in form.
OperationRun: TypeAlias = Callable[
    [str, str, str, bytes, bytes, bool, dict[str, Any] | None, bool], bytes
]
# A run of blocks in order: the export of the package, or its stand-in form.
BlocksRun: TypeAlias = Callable[[str, str, bytes, list[bytes], bool, dict[str, Any] | None], bytes]


# The block cases whose first block carries the leanXMSS signature of its proposer.
# Each one comes with the error that a flipped byte in any field of that signature raises.
PQ_SIGNED = {
    "minimal/sanity/blocks/empty_proof_without_attestations": Rejection(
        "EthLib.Consensus.TransitionError.invalidBlockSignature 14 1", 54
    ),
    "minimal/sanity/blocks/timely_attestation_for_grandparent_uses_its_payload_availability": (
        Rejection("EthLib.Consensus.TransitionError.invalidBlockSignature 14 1", 54)
    ),
}


def _parts(case: Path) -> tuple[str, ...]:
    """The preset, the fork, the runner, the handler, the suite and the name of a case."""
    return case.relative_to(FILES).parts


def _preset(case: Path) -> str:
    """The preset of a case."""
    return _parts(case)[0]


def _handler(case: Path) -> str:
    """The handler of a case."""
    return _parts(case)[3]


def _name(case: Path) -> str:
    """The preset, the runner, the handler, the suite unless it is pyspec_tests, and the name."""
    preset, _, runner, handler, suite, name = _parts(case)
    return "/".join(
        part for part in (preset, runner, handler, suite, name) if part != "pyspec_tests"
    )


def _meta(case: Path) -> dict[str, JsonValue]:
    """The metadata of a case, empty when it has no meta file."""
    path = case / "meta.yaml"
    return as_object(yaml_values.load(path)) if path.exists() else {}


def _read(path: Path) -> bytes:
    """The decompressed bytes of a Snappy file."""
    return snappy.decompress(path.read_bytes())


def _config(case: Path) -> dict[str, JsonValue] | None:
    """The configuration of a case, in Lean's form, or None when it has none."""
    path = case / "config.yaml"
    if not path.exists():
        return None
    return replacements(as_object(yaml_values.load(path)), _preset(case))


def _verify(case: Path) -> bool:
    """Whether a case runs with the signature checks on."""
    meta = _meta(case)
    # Setting 2 marks placeholder signatures, which the case must not check.
    return "bls_setting" not in meta or as_int(meta, "bls_setting") != 2


class Transition(NamedTuple):
    """A transition case: its pre state, the fork epoch of PQ, and its blocks on each side of it."""

    pre: bytes
    fork_epoch: int
    heze_blocks: list[bytes]
    pq_blocks: list[bytes]


def _transition(case: Path) -> Transition:
    """The pre state, the fork epoch and the blocks of a transition case."""
    meta = _meta(case)
    assert as_str(meta, "post_fork") == "pq"
    count, fork_block = as_int(meta, "blocks_count"), as_int(meta, "fork_block")
    blocks = _blocks(case)
    assert len(blocks) == count
    # The blocks up to the index `fork_block` are Heze blocks.
    return Transition(
        _read(case / "pre.ssz_snappy"),
        as_int(meta, "fork_epoch"),
        blocks[: fork_block + 1],
        blocks[fork_block + 1 :],
    )


def _blocks(case: Path) -> list[bytes]:
    """The blocks of a case, in order."""
    count = as_int(_meta(case), "blocks_count")
    # A block file beyond the count would be pinned but never run.
    names = {f"blocks_{index}.ssz_snappy" for index in range(count)}
    assert {path.name for path in case.glob("blocks_*.ssz_snappy")} == names
    return [_read(case / f"blocks_{index}.ssz_snappy") for index in range(count)]


def _fork_epochs(preset: str, fork_epoch: int) -> dict[str, int]:
    """The fork epochs of a transition case: every fork before PQ at 0, and PQ at its epoch."""
    keys = [key for key in consensus.config(preset) if key.endswith("_FORK_EPOCH")]
    return dict.fromkeys(keys, 0) | {"PQ_FORK_EPOCH": fork_epoch}


def _case_dirs(runner: str, handler: str = "*") -> list[Path]:
    """The case directories of a runner, or of one of its handlers, in each preset."""
    return sorted(FILES.glob(f"*/pq/{runner}/{handler}/*/*"))


def _params(runner: str, handler: str = "*") -> list[pytest.ParameterSet]:
    """Every vendored case of a runner, or of one of its handlers."""
    return [_param(case) for case in _case_dirs(runner, handler)]


def _param(case: Path) -> pytest.ParameterSet:
    """A case by its name."""
    return pytest.param(case, id=_name(case))


def _case(name: str) -> Path:
    """The directory of a case, from its name."""
    preset, runner, handler, case = name.split("/")
    return FILES / preset / "pq" / runner / handler / "pyspec_tests" / case


Run = TypeVar("Run")


def _needs_stand_in(proof: bytes, claims: list[tuple[bytes, bytes]]) -> bool:
    pytest.skip("this vector uses concatenated signatures and requires ETHLIB_TEST_EXPORTS=1")


def _run_of(monkeypatch: pytest.MonkeyPatch, stand_in: Run, default: Run) -> Run:
    """Run the reference checks when available, or skip only cases that reach a synthetic proof."""
    if pyspec_stark.AVAILABLE:
        return stand_in
    pyspec_stark.fail_if_asked()
    # A release build can run the other vectors with the public functions.
    monkeypatch.setattr(_aggregate, "verify", _needs_stand_in)
    return default


def _rejects(run: Callable[[], bytes], case: Path) -> None:
    """Check that a run fails as the table says, or with an error that the source also raises."""
    rejection = REJECTIONS.get(_name(case))
    try:
        run()
    except consensus.TransitionError as error:
        if rejection is None:
            rejections.check_transition(error, _name(case))
        else:
            assert (error.message, error.code) == rejection
        return
    raise AssertionError(f"{_name(case)}: EthLib accepts a case that has no post state")


def _check(run: Callable[[], bytes], case: Path, post_file: str = "post") -> None:
    """Check a run against the post state of a case, or check its rejection when it has none."""
    post = case / f"{post_file}.ssz_snappy"
    if post.exists():
        assert run() == _read(post)
    else:
        _rejects(run, case)


def test_digests() -> None:
    lines = (FILES / "SHA256SUMS").read_text().splitlines()
    entries = [line.split() for line in lines if line and not line.startswith("#")]
    assert all(len(entry) == 2 for entry in entries)
    assert sorted(name for _, name in entries) == sorted(
        path.relative_to(FILES).as_posix()
        for path in FILES.rglob("*")
        if path.is_file() and path.name not in ("SHA256SUMS", "README.md")
    )
    for digest, name in entries:
        assert hashlib.sha256((FILES / name).read_bytes()).hexdigest() == digest, name


def test_case_counts() -> None:
    # An empty or a missing directory would pass the tests below in silence.
    cases = [case for case in _case_dirs("*") if _parts(case)[2] != "ssz_static"]
    found = Counter((_preset(case), _parts(case)[2], _handler(case)) for case in cases)
    assert dict(found) == COUNTS
    # Each static SSZ suite of each container holds one case, except the suite of limits.
    for preset, suites in SSZ_STATIC_SUITES.items():
        cases = [case for case in _case_dirs("ssz_static") if _preset(case) == preset]
        # The suite of limits holds one case at the limit and one past it for each list it fills.
        limits = [case for case in cases if _parts(case)[4] == "ssz_limit"]
        ends = ("_at_limit", "_over_limit")
        lists = {
            (_handler(case), case.name.removesuffix(ends[0]).removesuffix(ends[1]))
            for case in limits
        }
        assert len(lists) == SSZ_LIMIT_LISTS[preset], preset
        assert sorted((_handler(case), case.name) for case in limits) == sorted(
            (handler, field + end) for handler, field in lists for end in ends
        ), preset
        cases = [case for case in cases if _parts(case)[4] != "ssz_limit"]
        containers = {_handler(case) for case in cases}
        assert len(containers) == SSZ_STATIC_CONTAINERS, preset
        pairs = Counter((_handler(case), _parts(case)[4]) for case in cases)
        assert pairs == dict.fromkeys(((c, s) for c in containers for s in suites), 1), preset


def test_tables_name_cases() -> None:
    # A case that a table names, and that the vectors lack, would never run.
    for name in (*REJECTIONS, *STARK_GOSSIP, *STARK_OPERATIONS, *PQ_SIGNED):
        assert _case(name).is_dir(), name
    # The cases with invalid proofs run with the checks on.
    # It expects a rejection of the invalid proof.
    for name in STARK_GOSSIP:
        assert _verify(_case(name)), name
        assert any(outcome != "valid" for outcome, _ in _expected(_case(name))), name
    for name in STARK_OPERATIONS:
        assert _verify(_case(name)), name
        assert not (_case(name) / "post.ssz_snappy").exists(), name
    # Each case of the table of rejections has no post state.
    for name in REJECTIONS:
        assert not (_case(name) / "post.ssz_snappy").exists(), name
    # Each case of the table of signed blocks is one whose first block is flipped below.
    signed = {_name(case) for case in _signed_block_cases()}
    assert set(PQ_SIGNED) <= signed


@pytest.mark.parametrize("case", _params("fork", "fork"))
def test_upgrade(case: Path) -> None:
    assert _meta(case) == {"fork": "pq"}
    upgraded = consensus.upgrade_state(_preset(case), "pq", _read(case / "pre.ssz_snappy"))
    assert upgraded == _read(case / "post.ssz_snappy")


def _operation(case: Path, *, run: OperationRun) -> bytes:
    """The state after the operation of a case, by a run of the export or of its stand-in form."""
    handler = _handler(case)
    if handler == "withdrawals":
        # The withdrawals take no operation from Gloas on, so their cases have no operation file.
        operation = b""
    else:
        operation = _read(case / f"{OPERATION_FILES.get(handler, handler)}.ssz_snappy")
    # The answer of the execution layer to a payload, which the case fixes.
    execution = case / "execution.yaml"
    valid = True
    if execution.exists():
        answer = as_object(yaml_values.load(execution))["execution_valid"]
        assert isinstance(answer, bool)
        valid = answer
    pre = _read(case / "pre.ssz_snappy")
    # For an attestation, the export takes the parent block from the state.
    # That parent block is the latest block header of the state, whose slot starts at byte 64.
    meta = _meta(case)
    if "parent_slot" in meta:
        assert as_int(meta, "parent_slot") == int.from_bytes(pre[64:72], "little")
    return run(_preset(case), "pq", handler, pre, operation, _verify(case), _config(case), valid)


@pytest.mark.parametrize("case", _params("operations"))
def test_operation(case: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    run: OperationRun = _run_of(
        monkeypatch, pyspec_stark.process_operation, consensus.process_operation
    )
    _check(lambda: _operation(case, run=run), case)


@pytest.mark.parametrize("case", _params("epoch_processing"))
def test_epoch_step(case: Path) -> None:
    pre = _read(case / "pre.ssz_snappy")

    def run() -> bytes:
        return consensus.process_epoch(_preset(case), "pq", _handler(case), pre, _config(case))

    _check(run, case)


def _whole_epoch_cases() -> list[Path]:
    """The epoch cases that give the state before the whole epoch transition."""
    return [
        case for case in _case_dirs("epoch_processing") if (case / "pre_epoch.ssz_snappy").exists()
    ]


def test_whole_epoch_files_pair() -> None:
    # A case gives both states or neither, or only the first when its step aborts.
    for case in _case_dirs("epoch_processing"):
        names = {path.stem for path in case.glob("*_epoch.ssz_snappy")}
        whole = (
            {"pre_epoch"}
            if not (case / "post.ssz_snappy").exists()
            else {"pre_epoch", "post_epoch"}
        )
        assert names in (set(), whole), _name(case)
    # Each step that PQ adds or changes has a case that runs the whole transition.
    handlers = {_handler(case) for case in _whole_epoch_cases()}
    pq_steps = {"aggregation_committee_window", "pending_deposits", "preregistration_expiry"}
    assert pq_steps <= handlers


@pytest.mark.parametrize("case", [_param(case) for case in _whole_epoch_cases()])
def test_whole_epoch(case: Path) -> None:
    # The state before the transition has run the slot step of the last slot of its epoch.
    # The steps run in order here, so a step that reads the result of an earlier one is checked.
    pre = _read(case / "pre_epoch.ssz_snappy")

    def run() -> bytes:
        return consensus.process_epoch(_preset(case), "pq", "epoch", pre, _config(case))

    _check(run, case, "post_epoch")


def _block_run(case: Path, blocks: list[bytes], verify: bool, *, run: BlocksRun) -> bytes:
    """The state after some blocks from the pre state of a case."""
    pre = _read(case / "pre.ssz_snappy")
    return run(_preset(case), "pq", pre, blocks, verify, _config(case))


def _block_cases() -> list[Path]:
    """The cases that run blocks from a PQ state."""
    return [*_case_dirs("sanity", "blocks"), *_case_dirs("random"), *_case_dirs("finality")]


@pytest.mark.parametrize("case", [_param(case) for case in _block_cases()])
def test_blocks(case: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    # Each block names the root of the state after it, and the transition checks it.
    # With the module of the tests, the STARK proofs are checked as the source checks them.
    run: BlocksRun = _run_of(
        monkeypatch, pyspec_stark.state_transitions, consensus.state_transitions
    )
    _check(lambda: _block_run(case, _blocks(case), _verify(case), run=run), case)


@pytest.mark.parametrize("case", _params("sanity", "slots"))
def test_slots(case: Path) -> None:
    slots = yaml_values.load(case / "slots.yaml")
    assert isinstance(slots, int)
    pre = _read(case / "pre.ssz_snappy")
    got = consensus.process_slots(_preset(case), "pq", pre, slots, _config(case))
    assert got == _read(case / "post.ssz_snappy")


@pytest.mark.parametrize("case", _params("rewards"))
def test_rewards(case: Path) -> None:
    # A case holds each kind of deltas of PQ, which are those of Altair.
    assert {path.stem for path in case.glob("*_deltas.ssz_snappy")} == set(DELTAS)
    pre = _read(case / "pre.ssz_snappy")
    got = consensus.rewards_deltas_batch(_preset(case), "pq", list(DELTAS), pre, _config(case))
    assert got == [_read(case / f"{kind}.ssz_snappy") for kind in DELTAS]


@pytest.mark.parametrize(
    "case", [_param(case) for case in _case_dirs("ssz_static") if not is_past_limit(case)]
)
def test_ssz_static(case: Path) -> None:
    # The container decodes, has the root of the case, and encodes back to the same bytes.
    data = _read(case / "serialized.ssz_snappy")
    root = as_str(as_object(yaml_values.load(case / "roots.yaml")), "root")
    got_root, encoded = consensus.ssz_static(_preset(case), "pq", _handler(case), data)
    assert "0x" + got_root.hex() == root
    assert encoded == data


@pytest.mark.parametrize(
    "case", [_param(case) for case in _case_dirs("ssz_static") if is_past_limit(case)]
)
def test_ssz_list_past_its_limit_does_not_decode(case: Path) -> None:
    check_past_limit(_preset(case), "pq", _handler(case), case)


# The containers of Heze that PQ drops, as the containers of the source at PQ show.
# A voluntary exit becomes an execution request.
# A block holds no sync aggregate, change of credentials or aggregate of payload votes.
# The state holds preregistrations in place of the registrations, and PQ has no light client.
DROPPED_AT_PQ = (
    "VoluntaryExit",
    "SignedVoluntaryExit",
    "SyncCommittee",
    "SyncAggregate",
    "SyncCommitteeMessage",
    "SyncCommitteeContribution",
    "ContributionAndProof",
    "SignedContributionAndProof",
    "SyncAggregatorSelectionData",
    "BLSToExecutionChange",
    "SignedBLSToExecutionChange",
    "PayloadAttestation",
    "IndexedPayloadAttestation",
    "ValidatorPQRegistration",
    "BuilderPQRegistration",
    "LightClientHeader",
    "LightClientBootstrap",
    "LightClientUpdate",
    "LightClientFinalityUpdate",
    "LightClientOptimisticUpdate",
)


@pytest.mark.parametrize("container", DROPPED_AT_PQ)
def test_no_container_dropped_at_pq(container: str) -> None:
    # No static SSZ case names the container at PQ.
    assert not any(_handler(case) == container for case in _case_dirs("ssz_static"))
    with raises(SszError, f"pq removes the container {container}"):
        consensus.ssz_static("minimal", "pq", container, b"")


def _expected(case: Path) -> list[tuple[str, str | None]]:
    """The outcome and the reason that a gossip case expects for each of its messages."""
    return [
        (message["expected"], message.get("reason")) for message in gossip_meta(case)["messages"]
    ]


@pytest.mark.parametrize("case", _params("networking"))
def test_gossip(case: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    # Every topic of PQ, each message with its time, its subnet and its topic, in turn.
    run: gossip.GossipRun = _run_of(
        monkeypatch, pyspec_stark.gossip_validation, consensus.gossip_validation
    )
    gossip.run_case(_preset(case), "pq", case, run=run)


@pytest.mark.parametrize("case", [*_params("fork_choice"), *_params("fast_confirmation")])
def test_fork_choice(case: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    # The steps of a case run on one store, which holds the blocks of every fork it meets.
    run: fork_choice.ForkChoiceRun = _run_of(
        monkeypatch, pyspec_stark.fork_choice, consensus.fork_choice
    )
    fork_choice.run_case(_preset(case), "pq", case, run=run)


@pytest.mark.skipif(sys.version_info < (3, 11), reason="leanVM requires Python 3.11 or later")
@pytest.mark.parametrize("name", [*STARK_GOSSIP, *STARK_OPERATIONS], ids=str)
def test_default_checks_reject_synthetic_proofs(name: str) -> None:
    # The real verifier must reject even the first concatenation of signatures.
    # Only the stand-in can reach the second proof in these vectors.
    case = _case(name)
    if name in STARK_GOSSIP:
        got, _ = gossip.gossip_outcomes(_preset(case), "pq", case, run=consensus.gossip_validation)
        assert got == [("reject", "invalid indexed attestation 1 stark")]
    else:
        with raises(
            consensus.TransitionError,
            "EthLib.Consensus.TransitionError.invalidIndexedAttestation 1",
        ) as error:
            _operation(case, run=consensus.process_operation)
        assert error.value.code == 16


# The four exports of `pyspec_stark` that the tests call in place of those of the package.
STAND_IN_EXPORTS = ("process_operation", "state_transitions", "fork_choice", "gossip_validation")


def test_no_module_of_the_package_calls_the_stand_in() -> None:
    # Only the extension built for the tests holds the stand-in exports, and only tests call them.
    package = Path(consensus.__file__).resolve().parents[1]
    modules = sorted(package.rglob("*.py"))
    assert modules
    for module in modules:
        assert "pyspec_stark" not in module.read_text(), module


@pytest.mark.parametrize("export", STAND_IN_EXPORTS)
def test_stand_in_takes_the_arguments_of_the_package(export: str) -> None:
    # Each stand-in form takes the arguments of the export of the package, in its order.
    expected = inspect.signature(getattr(consensus, export))
    assert inspect.signature(getattr(pyspec_stark, export)) == expected


@pytest.mark.parametrize(
    "edit",
    [
        pytest.param(lambda data: data + b"\x00", id="trailing_byte"),
        pytest.param(lambda data: data[:-1], id="short_signature"),
    ],
)
def test_stand_in_reads_every_byte_of_a_proof(edit: Callable[[bytes], bytes]) -> None:
    if not pyspec_stark.AVAILABLE:
        pyspec_stark.fail_if_asked()
        pytest.skip("the extension has no STARK stand-in")
    # The last field of a slashing is the proof of its second attestation.
    # So a byte added at its end, or its last byte removed, changes that proof alone.
    case = _case("minimal/operations/attester_slashing/basic_double")
    slashing = _read(case / "attester_slashing.ssz_snappy")
    slashing = edit(slashing)
    pre = _read(case / "pre.ssz_snappy")
    args = ("minimal", "pq", "attester_slashing", pre, slashing, True, _config(case))
    with raises(
        consensus.TransitionError, "EthLib.Consensus.TransitionError.invalidIndexedAttestation 2"
    ) as error:
        pyspec_stark.process_operation(*args)
    assert error.value.code == 16


@pytest.mark.skipif(sys.version_info < (3, 11), reason="py-lean-pq requires Python 3.11 or later")
def test_proposer_slashing_checks_the_leaf_in_the_signature() -> None:
    """The same header verifies at another leaf only with a signature made there."""
    import py_lean_pq

    case = _case("minimal/operations/proposer_slashing/basic")
    pre = _read(case / "pre.ssz_snappy")
    slashing = _read(case / "proposer_slashing.ssz_snappy")
    # Each half is a 112-byte header and its signature.
    second = len(slashing) // 2
    header, original = slashing[:112], slashing[112:second]
    assert original[:4] == b"\x01\x00\x00\x00"
    # The test keys and their leaf range come from the PQ generator (tests/consensus/pq/README.md).
    proposer = u64(header, 8)
    key = py_lean_pq.XmssSecretKey.from_seed_pruned((proposer + 1).to_bytes(32, "big"), 0, 1023)
    # Slot zero uses the proposer domain of epoch zero.
    assert u64(header, 0) == 0
    root = signing_root(pre, header_root(header), domain_type=0, epoch=0)
    # leanXMSS signs the root padded with zero bytes to 36 bytes.
    message = root + bytes(4)
    py_lean_pq.xmss_verify(key.public_key, message, original)

    def process(signature: bytes) -> bytes:
        operation = header + signature + slashing[second:]
        return consensus.process_operation("minimal", "pq", "proposer_slashing", pre, operation)

    # Sign the first header at the last leaf of the test key, keeping the second signed header.
    signed = key.sign(message, 1023)
    assert signed[:4] == b"\xff\x03\x00\x00"
    post = _read(case / "post.ssz_snappy")
    assert process(original) == post
    assert process(signed) == post
    # Replacing just the index of the original signature fails.
    error = f"EthLib.Consensus.TransitionError.invalidHeaderSignature {proposer} 0x{root.hex()}"
    with raises(consensus.TransitionError, error) as info:
        process(signed[:4] + original[4:])
    assert info.value.code == 14


# A byte in each field of a leanXMSS signature, as a byte of the signed block.
# The signed block starts with the 4-byte offset of its message, then its signature.
# The signature holds the 4-byte leaf index, the 18-byte randomizer, then 72 chain values.
# Each chain value has 18 bytes, and the path follows them.
XMSS_FIELD_BYTES = {
    "leaf_index": 4,
    "randomizer": 4 + 4,
    "chain_value": 40,
    "path": 4 + 4 + 18 + 72 * 18,
}


def _flip_signature(block: bytes, at: int = 40) -> bytes:
    """A signed block with one byte of its signature flipped."""
    # Byte 40 is in the signature of each fork: of BLS, and of a chain value of leanXMSS.
    return block[:at] + bytes([block[at] ^ 1]) + block[at + 1 :]


@pytest.mark.parametrize("at", XMSS_FIELD_BYTES.values(), ids=XMSS_FIELD_BYTES)
@pytest.mark.parametrize("name", sorted(PQ_SIGNED))
def test_pq_signatures_are_checked(name: str, at: int) -> None:
    # With the checks on, the case runs to its post state in the test of the blocks.
    # A flipped byte in any field of the leanXMSS signature of its first block fails that block.
    case = _case(name)
    blocks = _blocks(case)
    blocks[0] = _flip_signature(blocks[0], at)
    with raises(consensus.TransitionError, PQ_SIGNED[name].message) as error:
        _block_run(case, blocks, verify=True, run=consensus.state_transitions)
    assert error.value.code == PQ_SIGNED[name].code
    # With the checks off, the same blocks give the post state.
    # A signature is not part of the state, so it alone made the difference.
    assert _block_run(case, blocks, verify=False, run=consensus.state_transitions) == _read(
        case / "post.ssz_snappy"
    )


def _signed_block_cases() -> list[Path]:
    """The block cases that run at least one block to their post state with the checks on."""
    return [
        case
        for case in _block_cases()
        if _verify(case)
        and (case / "post.ssz_snappy").exists()
        and as_int(_meta(case), "blocks_count") > 0
    ]


def _slot(block: bytes) -> int:
    """The slot of a signed block, the first field of its message."""
    message = int.from_bytes(block[:4], "little")
    return int.from_bytes(block[message : message + 8], "little")


@pytest.mark.parametrize("case", [_param(case) for case in _signed_block_cases()])
def test_block_signatures_are_checked(case: Path) -> None:
    # A flipped byte of the leanXMSS signature of the first block fails that block.
    blocks = _blocks(case)
    blocks[0] = _flip_signature(blocks[0])
    # The error names the proposer and the slot of the block.
    template = "EthLib.Consensus.TransitionError.invalidBlockSignature {n} {n}"
    with raises_shape(consensus.TransitionError, template) as error:
        _block_run(case, blocks, verify=True, run=consensus.state_transitions)
    assert str(error.value).split()[-1] == str(_slot(blocks[0]))
    assert error.value.code == 54
    # With the checks off, the same blocks give the post state.
    assert _block_run(case, blocks, verify=False, run=consensus.state_transitions) == _read(
        case / "post.ssz_snappy"
    )


class EnvelopeRun(NamedTuple):
    """An anchor, the steps to a block, and the signed envelope of the payload of that block."""

    anchor_state: bytes
    anchor_block: bytes
    steps: list[consensus.ForkChoiceStep]
    envelope: bytes
    builder_index: int
    block_root: str


def _self_built_envelope() -> EnvelopeRun:
    """The payload of the block of slot 1, which its proposer builds."""
    case = _case(
        "minimal/fork_choice/on_execution_payload_envelope/on_execution_payload_envelope_valid"
    )
    (block,) = case.glob("block_0x*.ssz_snappy")
    (envelope,) = case.glob("execution_payload_envelope_0x*.ssz_snappy")
    return EnvelopeRun(
        _read(case / "anchor_state.ssz_snappy"),
        _read(case / "anchor_block.ssz_snappy"),
        [("tick", 6), ("block", _read(block))],
        _read(envelope),
        2**64 - 1,
        block.name.removeprefix("block_").removesuffix(".ssz_snappy"),
    )


def _self_built_envelope_of_proposer_3() -> EnvelopeRun:
    """The payload of the block of slot 1 of a case whose proposer there is validator 3."""
    case = _case("minimal/fork_choice/get_head/get_head_full_payload_tiebreak")
    root = "0x6683e2a14a948f79291d6f1f2b8c16035c62e2dc9d67c8ffbff881ff89e5f67a"
    signed = _read(case / f"block_{root}.ssz_snappy")
    # A signed block starts with the offset of its message, which starts with its slot and proposer.
    message = signed[int.from_bytes(signed[:4], "little") :]
    assert int.from_bytes(message[:8], "little") == 1
    assert int.from_bytes(message[8:16], "little") == 3
    envelope = "0x841a7dba12d34a7b2ccdcb19c06b429c7f000cc5786d828ad84e488fc256f1c4"
    return EnvelopeRun(
        _read(case / "anchor_state.ssz_snappy"),
        _read(case / "anchor_block.ssz_snappy"),
        [("tick", 6), ("block", signed)],
        _read(case / f"execution_payload_envelope_{envelope}.ssz_snappy"),
        2**64 - 1,
        root,
    )


def _builder_envelope() -> EnvelopeRun:
    """The payload of the anchor block of a gossip case, which builder 0 builds."""
    case = _case(
        "minimal/networking/gossip_execution_payload_envelope/"
        "gossip_execution_payload_envelope__valid_max_withdrawals"
    )
    # The state of the case is the state after its first block, which anchors the store.
    anchor = gossip_meta(case)["blocks"][0]
    payload = anchor.get("payload")
    assert payload is not None
    signed = _read(case / f"{anchor['block']}.ssz_snappy")
    message = signed[int.from_bytes(signed[:4], "little") :]
    root, _ = consensus.ssz_static("minimal", "pq", "BeaconBlock", message)
    return EnvelopeRun(
        _read(case / "state.ssz_snappy"),
        message,
        # The envelope handler reads no time of the store, so no tick is needed.
        [],
        _read(case / f"{payload}.ssz_snappy"),
        0,
        "0x" + root.hex(),
    )


@pytest.mark.parametrize("at", XMSS_FIELD_BYTES.values(), ids=XMSS_FIELD_BYTES)
@pytest.mark.parametrize(
    "envelope",
    [_self_built_envelope, _self_built_envelope_of_proposer_3, _builder_envelope],
    ids=["self_build", "self_build_by_proposer_3", "builder"],
)
def test_envelope_signatures_are_checked(envelope: Callable[[], EnvelopeRun], at: int) -> None:
    # A self-built envelope is signed with the leanXMSS key of the proposer of its block.
    # That proposer is validator 0 in one case and validator 3 in the other.
    # So the key is not always that of validator 0.
    # Any other envelope is signed with the leanXMSS key of its builder.
    # Both are checked: a flipped byte in any field of the signature drops the envelope.
    run = envelope()

    def last_outcome(
        signed: bytes, verify: bool
    ) -> list[consensus.StepRead | consensus.ForkChoiceError | None]:
        steps: list[consensus.ForkChoiceStep] = [*run.steps, ("execution_payload", signed)]
        return consensus.fork_choice(
            "minimal", "pq", run.anchor_state, run.anchor_block, steps, verify
        )[-1]

    assert last_outcome(run.envelope, verify=True) == [None]
    # A signed envelope, like a signed block, starts with the offset of its message.
    changed = _flip_signature(run.envelope, at)
    (rejection,) = last_outcome(changed, verify=True)
    assert isinstance(rejection, consensus.ForkChoiceError)
    assert rejection.code == 10
    assert str(rejection) == (
        "the state transition fails: EthLib.Consensus.TransitionError.invalidEnvelopeSignature "
        f"{run.builder_index} {run.block_root}"
    )
    # With the checks off the store keeps the same envelope: only its signature changed.
    assert last_outcome(changed, verify=False) == [None]


@pytest.mark.parametrize("case", _params("transition", "core"))
def test_transition(case: Path) -> None:
    # Each block names the root of the state after it, and the transition checks it.
    # The blocks run with the checks on, as the meta file of each case asks.
    assert _verify(case)
    transition = _transition(case)
    preset = _preset(case)
    epochs = _fork_epochs(preset, transition.fork_epoch)
    heze_blocks, pq_blocks = transition.heze_blocks, transition.pq_blocks
    # The Heze blocks run with the BLS checks on.
    last_heze = consensus.state_transitions_across(
        preset,
        "hegota",
        transition.pre,
        ["hegota"] * len(heze_blocks),
        heze_blocks,
        verify=True,
        config=epochs,
    )

    def across_the_fork() -> bytes:
        # The PQ blocks run with the checks on: leanXMSS signatures are verified.
        return consensus.state_transitions_across(
            preset,
            "hegota",
            last_heze,
            ["pq"] * len(pq_blocks),
            pq_blocks,
            verify=True,
            config=epochs,
        )

    _check(across_the_fork, case)


@pytest.mark.parametrize("kind", ["attester", "proposer_v2", "ptc"])
def test_duty_keys_follow_the_fork_of_the_state(kind: str) -> None:
    # EthLib's choice (SOUNDNESS.md): the key follows the fork of the state, not of the epoch.
    # So the last Heze state gives BLS keys for the first PQ epoch, and the PQ state leanXMSS keys.
    case = _case("minimal/transition/core/transition_full_last_pre_fork_payload")
    transition = _transition(case)
    epoch = transition.fork_epoch
    assert epoch == 2
    epochs = _fork_epochs("minimal", epoch)
    # Replay the signed blocks to the last Heze slot, and use the pinned post state at PQ.
    last_heze = consensus.state_transitions_across(
        "minimal",
        "hegota",
        transition.pre,
        ["hegota"] * len(transition.heze_blocks),
        transition.heze_blocks,
        verify=True,
        config=epochs,
    )
    post_pq = _read(case / "post.ssz_snappy")
    # Each of the first three validators attests, and some sit in a PTC, in both states.
    #
    # Proposer duties take no indices.
    indices = [] if kind == "proposer_v2" else [0, 1, 2]
    for fork, state, slot, width in (("hegota", last_heze, 15, 48), ("pq", post_pq, 16, 36)):
        fields = consensus.api_json("minimal", fork, "BeaconState", state)
        assert as_str(fields, "slot") == str(slot)
        validators = as_list(fields, "validators")
        answer = consensus.api_duties(
            "minimal", fork, state, kind, epoch, bytes(32), indices=indices, config=epochs
        )
        duties = as_list(answer, "data")
        assert duties
        if kind == "attester":
            assert [as_str(duty, "validator_index") for duty in duties] == ["0", "1", "2"]
        for duty in duties:
            # In the minimal preset, slots 16 to 23 belong to the first PQ epoch.
            assert 16 <= int(as_str(duty, "slot")) < 24
            key, index = as_str(duty, "pubkey"), as_str(duty, "validator_index")
            assert not indices or int(index) in indices
            assert len(bytes.fromhex(key.removeprefix("0x"))) == width, (fork, kind)
            # The key is that of the validator in the decoded state, and the registry maps it back.
            assert key == as_str(validators[int(index)], "pubkey")
            record = consensus.api_registry_query("minimal", fork, state, "validator", ids=[key])
            assert as_str(record, "data", "index") == index


def test_heze_signatures_are_checked() -> None:
    # A byte of the signature of block 3, at slot 4, flipped: the checks reject the block.
    case = _case("minimal/transition/core/transition_full_last_pre_fork_payload")
    transition = _transition(case)
    blocks = list(transition.heze_blocks)
    blocks[3] = _flip_signature(blocks[3])
    forks = ["hegota"] * len(blocks)
    epochs = _fork_epochs("minimal", transition.fork_epoch)
    with raises(
        consensus.TransitionError, "EthLib.Consensus.TransitionError.invalidBlockSignature 12 4"
    ) as error:
        consensus.state_transitions_across(
            "minimal", "hegota", transition.pre, forks, blocks, verify=True, config=epochs
        )
    assert error.value.code == 54
    # With the checks off, the same blocks give the state of the intact ones with the checks on.
    #
    # A signature is not part of the state, so it alone made the difference.
    intact = consensus.state_transitions_across(
        "minimal",
        "hegota",
        transition.pre,
        forks,
        transition.heze_blocks,
        verify=True,
        config=epochs,
    )
    corrupted = consensus.state_transitions_across(
        "minimal", "hegota", transition.pre, forks, blocks, verify=False, config=epochs
    )
    assert corrupted == intact


def test_pq_block_signature_is_checked() -> None:
    # A byte of the leanXMSS signature of the first PQ block flipped: the checks reject the block.
    #
    # The intact block runs to the post state in the transition test above.
    #
    # The error names the proposer and the slot of the block.
    case = _case("minimal/transition/core/transition_full_last_pre_fork_payload")
    transition = _transition(case)
    pq_blocks = [_flip_signature(transition.pq_blocks[0]), *transition.pq_blocks[1:]]
    blocks = transition.heze_blocks + pq_blocks
    forks = ["hegota"] * len(transition.heze_blocks) + ["pq"] * len(pq_blocks)
    epochs = _fork_epochs("minimal", transition.fork_epoch)
    with raises(
        consensus.TransitionError, "EthLib.Consensus.TransitionError.invalidBlockSignature 61 16"
    ) as error:
        consensus.state_transitions_across(
            "minimal", "hegota", transition.pre, forks, blocks, verify=True, config=epochs
        )
    assert error.value.code == 54
    # With the checks off, the same blocks give the post state: only the signature changed.
    corrupted = consensus.state_transitions_across(
        "minimal", "hegota", transition.pre, forks, blocks, verify=False, config=epochs
    )
    assert corrupted == _read(case / "post.ssz_snappy")
