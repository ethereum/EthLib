"""The upgrade to PQ and its first blocks against the vectors of the consensus-specs pq branch."""

import hashlib
from pathlib import Path
from typing import NamedTuple

import pytest

import yaml_values
from ethlib import JsonValue, consensus
from ethlib.networking import snappy
from json_values import as_int, as_object, as_str
from raising import raises

FILES = Path(__file__).resolve().parents[4] / "tests" / "consensus" / "pq"
PRESET = "minimal"
CASES = FILES / PRESET / "pq"

# The rejection of the first PQ block of the case without a post state.
# The block adds a voluntary exit to the requests of its parent, a Heze payload.
# Heze requests hold no voluntary exits, and the error counts the requests that only PQ holds.
REJECTION = "EthLib.Consensus.TransitionError.preForkParentPqRequests 1"
REJECTION_CODE = 92


def _meta(case: Path) -> dict[str, JsonValue]:
    """The metadata of a case."""
    return as_object(yaml_values.load(case / "meta.yaml"))


def _read(path: Path) -> bytes:
    """The decompressed bytes of a Snappy file."""
    return snappy.decompress(path.read_bytes())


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
    # A block file beyond the count would be pinned but never run.
    names = {f"blocks_{index}.ssz_snappy" for index in range(count)}
    assert {path.name for path in case.glob("blocks_*.ssz_snappy")} == names
    blocks = [_read(case / f"blocks_{index}.ssz_snappy") for index in range(count)]
    # The blocks up to the index `fork_block` are Heze blocks.
    return Transition(
        _read(case / "pre.ssz_snappy"),
        as_int(meta, "fork_epoch"),
        blocks[: fork_block + 1],
        blocks[fork_block + 1 :],
    )


def _fork_epochs(fork_epoch: int) -> dict[str, int]:
    """The fork epochs of a transition case: every fork before PQ at 0, and PQ at its epoch."""
    keys = [key for key in consensus.config(PRESET) if key.endswith("_FORK_EPOCH")]
    return dict.fromkeys(keys, 0) | {"PQ_FORK_EPOCH": fork_epoch}


def _cases(runner: str, handler: str) -> list[pytest.ParameterSet]:
    """Every vendored case of a runner and a handler, by its name."""
    suite = CASES / runner / handler / "pyspec_tests"
    return [pytest.param(case, id=case.name) for case in sorted(suite.iterdir())]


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
    # An empty directory would pass the tests below in silence.
    assert (len(_cases("fork", "fork")), len(_cases("transition", "core"))) == (16, 3)


@pytest.mark.parametrize("case", _cases("fork", "fork"))
def test_upgrade(case: Path) -> None:
    assert _meta(case) == {"fork": "pq"}
    upgraded = consensus.upgrade_state(PRESET, "pq", _read(case / "pre.ssz_snappy"))
    assert upgraded == _read(case / "post.ssz_snappy")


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
        # The checks of the bindings reject every leanXMSS signature and STARK proof.
        # So the PQ blocks run with every signature check off, BLS included.
        return consensus.state_transitions_across(
            PRESET,
            "hegota",
            last_heze,
            ["pq"] * len(pq_blocks),
            pq_blocks,
            verify=False,
            config=epochs,
        )

    post = case / "post.ssz_snappy"
    if post.exists():
        assert across_the_fork() == _read(post)
    else:
        with raises(consensus.TransitionError, REJECTION) as error:
            across_the_fork()
        assert error.value.code == REJECTION_CODE


def test_heze_signatures_are_checked() -> None:
    # A byte of the signature of block 3, at slot 4, flipped: the checks reject the block.
    #
    # The signed block starts with the offset of its message, then the 96 bytes of the signature.
    case = CASES / "transition" / "core" / "pyspec_tests" / "transition_full_last_pre_fork_payload"
    transition = _transition(case)
    blocks = list(transition.heze_blocks)
    blocks[3] = blocks[3][:40] + bytes([blocks[3][40] ^ 1]) + blocks[3][41:]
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


def test_signature_checks_reject_the_pq_block() -> None:
    # With the checks on, the first PQ block fails on its leanXMSS signature.
    #
    # The checks of the bindings hold no leanXMSS verifier, and this test fails once they hold one.
    #
    # With them off, the transition test above runs the same block to the post state.
    #
    # The error names the proposer and the slot of the block.
    case = CASES / "transition" / "core" / "pyspec_tests" / "transition_full_last_pre_fork_payload"
    transition = _transition(case)
    blocks = transition.heze_blocks + transition.pq_blocks
    forks = ["hegota"] * len(transition.heze_blocks) + ["pq"] * len(transition.pq_blocks)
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
