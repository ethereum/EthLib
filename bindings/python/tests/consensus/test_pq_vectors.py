"""The PQ fork of EthLib against the vectors of the consensus-specs pq branch."""

import hashlib
from collections import Counter
from collections.abc import Callable
from pathlib import Path
from typing import Any, NamedTuple

import pytest

import yaml_values
from ethlib import JsonValue, consensus
from ethlib.networking import snappy
from json_values import as_int, as_object, as_str
from raising import raises

from .test_data_column import replacements
from .test_gossip_validation import case_store, gossip_meta

FILES = Path(__file__).resolve().parents[4] / "tests" / "consensus" / "pq"
PRESET = "minimal"
CASES = FILES / PRESET / "pq"

# The number of cases of each runner and handler.
COUNTS = {
    ("epoch_processing", "aggregation_committee_window"): 2,
    ("epoch_processing", "pending_deposits"): 6,
    ("epoch_processing", "preregistration_expiry"): 6,
    ("fork", "fork"): 16,
    ("networking", "gossip_attester_slashing"): 10,
    ("operations", "attestation"): 3,
    ("operations", "attester_slashing"): 3,
    ("operations", "builder_deposit_request"): 10,
    ("operations", "builder_exit_request"): 2,
    ("operations", "builder_preregistration_request"): 8,
    ("operations", "consolidation_request"): 3,
    ("operations", "deposit_request"): 6,
    ("operations", "parent_execution_payload"): 7,
    ("operations", "randao"): 2,
    ("operations", "validator_preregistration_request"): 6,
    ("operations", "voluntary_exit_request"): 7,
    ("operations", "withdrawal_request"): 4,
    ("random", "random"): 16,
    ("sanity", "blocks"): 3,
    ("transition", "core"): 3,
}

# The file of the operation of a handler, when it is not named after the handler.
OPERATION_FILES = {"parent_execution_payload": "block", "randao": "body"}


class Rejection(NamedTuple):
    """The message and the code of the error with which EthLib rejects a case."""

    message: str
    code: int


# The rejection of each case without a post state.
REJECTIONS = {
    # The first PQ block adds a voluntary exit to the requests of its parent, a Heze payload.
    # Heze requests hold no voluntary exits, and the error counts the requests that only PQ holds.
    "transition/core/transition_full_last_pre_fork_payload_with_voluntary_exit": Rejection(
        "EthLib.Consensus.TransitionError.preForkParentPqRequests 1", 92
    ),
    # The reveal is the VRF reveal of another validator than the proposer.
    "operations/randao/invalid_randao_reveal_of_other_validator": Rejection(
        "EthLib.Consensus.TransitionError.invalidRandaoReveal 14 0", 8
    ),
    # A block without attestations must carry the empty proof, and this one carries one byte.
    "sanity/blocks/invalid_proof_without_attestations": Rejection(
        "EthLib.Consensus.TransitionError.invalidStarkProof 0", 91
    ),
}

# The gossip cases that carry an invalid STARK proof, and that the bindings must reject.
# The checks of the bindings verify leanXMSS signatures, but leanVM gives no STARK verifier.
# So these cases fail against their meta file until the bindings hold one.
STARK_GOSSIP = (
    "networking/gossip_attester_slashing/gossip_attester_slashing__reject_invalid_stark_1",
    "networking/gossip_attester_slashing/"
    "gossip_attester_slashing__reject_invalid_stark_1_before_stark_2",
    "networking/gossip_attester_slashing/gossip_attester_slashing__reject_invalid_stark_2",
)
NO_STARK_VERIFIER = pytest.mark.xfail(
    strict=True,
    raises=AssertionError,
    reason="the bindings have no STARK verifier, so an invalid aggregate proof is accepted",
)

# The block cases whose first block carries the leanXMSS signature of its proposer.
# Each one comes with the error that a flipped byte of that signature raises.
PQ_SIGNED = {
    "sanity/blocks/empty_proof_without_attestations": Rejection(
        "EthLib.Consensus.TransitionError.invalidBlockSignature 14 1", 54
    ),
    "sanity/blocks/timely_attestation_for_grandparent_uses_its_payload_availability": Rejection(
        "EthLib.Consensus.TransitionError.invalidBlockSignature 14 1", 54
    ),
}


def _meta(case: Path) -> dict[str, JsonValue]:
    """The metadata of a case, empty when it has no meta file."""
    path = case / "meta.yaml"
    return as_object(yaml_values.load(path)) if path.exists() else {}


def _read(path: Path) -> bytes:
    """The decompressed bytes of a Snappy file."""
    return snappy.decompress(path.read_bytes())


def _config(case: Path) -> dict[str, Any] | None:
    """The configuration of a case, in Lean's form, or None when it has none."""
    path = case / "config.yaml"
    return replacements(as_object(yaml_values.load(path)), PRESET) if path.exists() else None


def _name(case: Path) -> str:
    """The runner, the handler and the name of a case."""
    return "/".join((case.parts[-4], case.parts[-3], case.name))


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


def _fork_epochs(fork_epoch: int) -> dict[str, int]:
    """The fork epochs of a transition case: every fork before PQ at 0, and PQ at its epoch."""
    keys = [key for key in consensus.config(PRESET) if key.endswith("_FORK_EPOCH")]
    return dict.fromkeys(keys, 0) | {"PQ_FORK_EPOCH": fork_epoch}


def _suites(runner: str, handler: str = "*") -> list[Path]:
    """The case directories of a runner, or of one of its handlers."""
    return sorted(CASES.glob(f"{runner}/{handler}/pyspec_tests/*"))


def _cases(runner: str, handler: str = "*") -> list[pytest.ParameterSet]:
    """Every vendored case of a runner, or of one of its handlers, by its name."""
    return [pytest.param(case, id=_name(case)) for case in _suites(runner, handler)]


def _case(name: str) -> Path:
    """The directory of a case, from its runner, its handler and its name."""
    runner, handler, case = name.split("/")
    return CASES / runner / handler / "pyspec_tests" / case


def _operation(case: Path, verify: bool) -> bytes:
    """The state after the operation of a case."""
    handler = case.parts[-3]
    operation = _read(case / f"{OPERATION_FILES.get(handler, handler)}.ssz_snappy")
    pre = _read(case / "pre.ssz_snappy")
    return consensus.process_operation(PRESET, "pq", handler, pre, operation, verify, _config(case))


def _block_run(case: Path, verify: bool) -> bytes:
    """The state after the blocks of a case."""
    pre = _read(case / "pre.ssz_snappy")
    return consensus.state_transitions(PRESET, "pq", pre, _blocks(case), verify, _config(case))


def _gossip(case: Path, verify: bool) -> list[tuple[str, str | None]]:
    """The outcome of each message of a gossip case, with the reason of a failure."""
    meta = gossip_meta(case)
    # `case_store` decodes a finalized checkpoint with a type before PQ, so no case may carry one.
    assert "finalized_checkpoint" not in meta
    messages = [
        (
            message.get("current_time_ms", 0),
            message.get("subnet_id", 0),
            _read(case / f"{message['message']}.ssz_snappy"),
        )
        for message in meta["messages"]
    ]
    store = case_store(PRESET, "pq", case, meta) | {"verify": verify}
    return consensus.gossip_validation(
        name=PRESET, fork="pq", topic=meta["topic"], messages=messages, **store
    )


def _rejects(run: Callable[[], bytes], rejection: Rejection) -> None:
    """Check that a run fails with the message and the code of a rejection."""
    with raises(consensus.TransitionError, rejection.message) as error:
        run()
    assert error.value.code == rejection.code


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
    found = Counter((case.parts[-4], case.parts[-3]) for case in _suites("*"))
    assert dict(found) == COUNTS


def test_tables_name_cases() -> None:
    # A case that a table names, and that the vectors lack, would never run.
    for name in (*REJECTIONS, *STARK_GOSSIP, *PQ_SIGNED):
        assert _case(name).is_dir(), name
    # Each case that fails for want of a STARK verifier runs with the checks on.
    # Its meta file expects a rejection of the invalid proof.
    for name in STARK_GOSSIP:
        assert _verify(_case(name)), name
        # A failed setup check would also count as the expected failure.
        assert "finalized_checkpoint" not in gossip_meta(_case(name)), name
        assert any(outcome != "valid" for outcome, _ in _expected(_case(name))), name
    # Each case without a post state has its rejection.
    names = {
        _name(case)
        for runner in ("operations", "epoch_processing", "sanity", "random", "transition")
        for case in _suites(runner)
        if not (case / "post.ssz_snappy").exists()
    }
    assert names == set(REJECTIONS)
    # Each block case that runs with the checks on has its test of a flipped signature.
    blocks = [*_suites("sanity", "blocks"), *_suites("random", "random")]
    assert {_name(case) for case in blocks if _verify(case)} == set(PQ_SIGNED)


@pytest.mark.parametrize("case", _cases("fork", "fork"))
def test_upgrade(case: Path) -> None:
    assert _meta(case) == {"fork": "pq"}
    upgraded = consensus.upgrade_state(PRESET, "pq", _read(case / "pre.ssz_snappy"))
    assert upgraded == _read(case / "post.ssz_snappy")


@pytest.mark.parametrize("case", _cases("operations"))
def test_operation(case: Path) -> None:
    verify = _verify(case)
    post = case / "post.ssz_snappy"
    if post.exists():
        assert _operation(case, verify) == _read(post)
    else:
        _rejects(lambda: _operation(case, verify), REJECTIONS[_name(case)])


@pytest.mark.parametrize("case", _cases("epoch_processing"))
def test_epoch_step(case: Path) -> None:
    pre = _read(case / "pre.ssz_snappy")
    got = consensus.process_epoch(PRESET, "pq", case.parts[-3], pre, _config(case))
    assert got == _read(case / "post.ssz_snappy")


@pytest.mark.parametrize("case", [*_cases("sanity", "blocks"), *_cases("random", "random")])
def test_blocks(case: Path) -> None:
    # Each block names the root of the state after it, and the transition checks it.
    verify = _verify(case)
    post = case / "post.ssz_snappy"
    if post.exists():
        assert _block_run(case, verify) == _read(post)
    else:
        _rejects(lambda: _block_run(case, verify), REJECTIONS[_name(case)])


def _expected(case: Path) -> list[tuple[str, str | None]]:
    """The outcome and the reason that a gossip case expects for each of its messages."""
    return [
        (message["expected"], message.get("reason")) for message in gossip_meta(case)["messages"]
    ]


@pytest.mark.parametrize(
    "case",
    [
        pytest.param(
            case, id=_name(case), marks=[NO_STARK_VERIFIER] if _name(case) in STARK_GOSSIP else []
        )
        for case in _suites("networking", "gossip_attester_slashing")
    ],
)
def test_gossip(case: Path) -> None:
    assert _gossip(case, _verify(case)) == _expected(case)


# A byte in each field of a leanXMSS signature, as a byte of the signed block.
# The signed block starts with the 4-byte offset of its message, then its signature.
# The signature holds the leaf index, the randomizer, 64 chain values, then the path.
XMSS_FIELD_BYTES = {"leaf_index": 4, "randomizer": 8, "chain_value": 40, "path": 4 + 20 + 16 * 64}


def _flip_signature(block: bytes, at: int = 40) -> bytes:
    """A signed block with one byte of its signature flipped."""
    # Byte 40 is in the signature of each fork: of BLS, and of a chain value of leanXMSS.
    return block[:at] + bytes([block[at] ^ 1]) + block[at + 1 :]


@pytest.mark.parametrize("at", XMSS_FIELD_BYTES.values(), ids=XMSS_FIELD_BYTES)
@pytest.mark.parametrize("name", sorted(PQ_SIGNED))
def test_pq_signatures_are_checked(name: str, at: int) -> None:
    # With the checks on, the case runs to its post state in the test above.
    # A flipped byte in any field of the leanXMSS signature of its first block fails that block.
    case = _case(name)
    assert _verify(case)
    blocks = _blocks(case)
    blocks[0] = _flip_signature(blocks[0], at)
    pre = _read(case / "pre.ssz_snappy")

    def run(verify: bool) -> bytes:
        return consensus.state_transitions(PRESET, "pq", pre, blocks, verify, _config(case))

    _rejects(lambda: run(True), PQ_SIGNED[name])
    # With the checks off, the same blocks give the post state.
    # A signature is not part of the state, so it alone made the difference.
    assert run(False) == _read(case / "post.ssz_snappy")


@pytest.mark.parametrize("case", _cases("transition", "core"))
def test_transition(case: Path) -> None:
    # Each block names the root of the state after it, and the transition checks it.
    transition = _transition(case)
    epochs = _fork_epochs(transition.fork_epoch)
    heze_blocks, pq_blocks = transition.heze_blocks, transition.pq_blocks
    # The Heze blocks run with the BLS checks on.
    last_heze = consensus.state_transitions_across(
        PRESET,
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
            PRESET,
            "hegota",
            last_heze,
            ["pq"] * len(pq_blocks),
            pq_blocks,
            verify=True,
            config=epochs,
        )

    post = case / "post.ssz_snappy"
    if post.exists():
        assert across_the_fork() == _read(post)
    else:
        _rejects(across_the_fork, REJECTIONS[_name(case)])


def test_heze_signatures_are_checked() -> None:
    # A byte of the signature of block 3, at slot 4, flipped: the checks reject the block.
    case = _case("transition/core/transition_full_last_pre_fork_payload")
    transition = _transition(case)
    blocks = list(transition.heze_blocks)
    blocks[3] = _flip_signature(blocks[3])
    forks = ["hegota"] * len(blocks)
    epochs = _fork_epochs(transition.fork_epoch)
    with raises(
        consensus.TransitionError, "EthLib.Consensus.TransitionError.invalidBlockSignature 12 4"
    ) as error:
        consensus.state_transitions_across(
            PRESET, "hegota", transition.pre, forks, blocks, verify=True, config=epochs
        )
    assert error.value.code == 54
    # With the checks off, the same blocks give the state of the intact ones with the checks on.
    #
    # A signature is not part of the state, so it alone made the difference.
    intact = consensus.state_transitions_across(
        PRESET, "hegota", transition.pre, forks, transition.heze_blocks, verify=True, config=epochs
    )
    corrupted = consensus.state_transitions_across(
        PRESET, "hegota", transition.pre, forks, blocks, verify=False, config=epochs
    )
    assert corrupted == intact


def test_pq_block_signature_is_checked() -> None:
    # A byte of the leanXMSS signature of the first PQ block flipped: the checks reject the block.
    #
    # The intact block runs to the post state in the transition test above.
    #
    # The error names the proposer and the slot of the block.
    case = _case("transition/core/transition_full_last_pre_fork_payload")
    transition = _transition(case)
    pq_blocks = [_flip_signature(transition.pq_blocks[0]), *transition.pq_blocks[1:]]
    blocks = transition.heze_blocks + pq_blocks
    forks = ["hegota"] * len(transition.heze_blocks) + ["pq"] * len(pq_blocks)
    with raises(
        consensus.TransitionError, "EthLib.Consensus.TransitionError.invalidBlockSignature 61 16"
    ) as error:
        consensus.state_transitions_across(
            PRESET,
            "hegota",
            transition.pre,
            forks,
            blocks,
            verify=True,
            config=_fork_epochs(transition.fork_epoch),
        )
    assert error.value.code == 54
    # With the checks off, the same blocks give the post state: only the signature changed.
    corrupted = consensus.state_transitions_across(
        PRESET,
        "hegota",
        transition.pre,
        forks,
        blocks,
        verify=False,
        config=_fork_epochs(transition.fork_epoch),
    )
    assert corrupted == _read(case / "post.ssz_snappy")
