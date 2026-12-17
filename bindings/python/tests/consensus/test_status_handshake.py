"""The verdict of the status handshake, against the store of a pinned fork choice case."""

import pytest

from ethlib import consensus
from ethlib.errors import ForkChoiceError
from raising import raises

from .test_beacon_api_debug import _blocks, _last_check, _store_case
from .test_fork_choice import _hex

# A case of the minimal preset whose store finalizes epoch 3.
FORK, PATH = "capella", "withholding/pyspec_tests/withholding_attack"
SLOTS_PER_EPOCH = 8
# Any local fork digest of 4 bytes.
DIGEST = bytes.fromhex("01020304")


def _verdict(
    finalized_epoch: int, finalized_root: bytes, *, digest: bytes = DIGEST, fork: str = FORK
) -> tuple[str, bytes | None]:
    """The verdict on a peer with a digest, a finalized checkpoint and a zero head."""
    case, config = _store_case(fork, PATH)
    peer = (digest, finalized_root, finalized_epoch, bytes(32), 0)
    return consensus.status_verdict(*case, DIGEST, peer, config=config)


def _finalized(fork: str = FORK) -> tuple[int, bytes]:
    checkpoint = _last_check(fork, PATH, "finalized_checkpoint")
    return int(checkpoint["epoch"]), _hex(checkpoint["root"])


def _checkpoint_block(epoch: int, fork: str = FORK) -> bytes:
    """The block of the local finalized chain at or before the first slot of an epoch."""
    blocks = _blocks(fork, PATH)
    root = "0x" + _finalized(fork)[1].hex()
    while blocks[root][0] > epoch * SLOTS_PER_EPOCH:
        root = blocks[root][1]
    return _hex(root)


def test_the_local_finalized_checkpoint_is_kept() -> None:
    epoch, root = _finalized()
    assert epoch == 3
    assert _verdict(epoch, root) == ("keep", None)


def test_another_fork_digest_is_another_fork() -> None:
    epoch, root = _finalized()
    assert _verdict(epoch, root, digest=bytes(4)) == ("other_fork", None)


def test_another_finalized_root_names_the_local_block() -> None:
    epoch, root = _finalized()
    assert _verdict(epoch, bytes(32)) == ("other_finalized", root)


@pytest.mark.parametrize("epoch", [1, 2])
def test_an_earlier_checkpoint_is_read_in_the_local_chain(epoch: int) -> None:
    local = _checkpoint_block(epoch)
    assert _verdict(epoch, local) == ("keep", None)
    assert _verdict(epoch, b"\x01" * 32) == ("other_finalized", local)


def test_a_later_checkpoint_is_kept() -> None:
    # The local chain has not finalized that epoch, so the node cannot tell.
    assert _verdict(4, b"\x01" * 32) == ("keep", None)


def test_the_zero_root_at_genesis_is_kept() -> None:
    assert _verdict(0, bytes(32)) == ("keep", None)


def test_another_root_at_genesis_names_the_genesis_block() -> None:
    assert _verdict(0, b"\x01" * 32) == ("other_finalized", _checkpoint_block(0))


def test_a_digest_of_the_wrong_size_is_rejected() -> None:
    epoch, root = _finalized()
    with raises(ForkChoiceError, "expected 4 bytes, got 3"):
        _verdict(epoch, root, digest=bytes(3))


@pytest.mark.parametrize("fork", ["fulu", "gloas"])
def test_later_forks_read_the_same_chain(fork: str) -> None:
    # From Gloas, the walk starts at the pending node of the finalized block.
    epoch, root = _finalized(fork)
    assert _verdict(epoch, root, fork=fork) == ("keep", None)
    assert _verdict(epoch, bytes(32), fork=fork) == ("other_finalized", root)
    local = _checkpoint_block(1, fork)
    assert _verdict(1, local, fork=fork) == ("keep", None)
    assert _verdict(1, b"\x01" * 32, fork=fork) == ("other_finalized", local)
