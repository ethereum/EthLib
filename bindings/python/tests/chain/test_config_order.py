"""The timeline order of the forks and blob schedules of a chain configuration, with EIP-6122."""

from ethlib.chain import ChainError, active_fork
from raising import raises


def test_block_fork_after_time_fork() -> None:
    """London by block after Berlin by time breaks EIP-6122, so the configuration is rejected."""
    config = {
        "chainId": 1,
        "depositContractAddress": bytes(20),
        "activations": [["berlin", "time", 0], ["london", "block", 0]],
    }
    with raises(ChainError, "config: a fork by block comes after a fork by time") as error:
        active_fork(config, 0, 0)
    assert error.value.code == 0


def test_time_fork_after_block_fork() -> None:
    """Shapella by time after Paris by block follows EIP-6122, and Shapella is active at time 0."""
    config = {
        "chainId": 1,
        "depositContractAddress": bytes(20),
        "activations": [["paris", "block", 0], ["shapella", "time", 0]],
    }
    assert active_fork(config, 0, 0) == "shapella"


def test_unordered_activations_rejected() -> None:
    """Activations listed out of fork order are rejected."""
    config = {
        "chainId": 1,
        "depositContractAddress": bytes(20),
        "activations": [["pectra", "time", 0], ["dencun", "time", 100]],
    }
    with raises(ChainError, "config: activations or blob schedules are not ordered") as error:
        active_fork(config, 0, 150)
    assert error.value.code == 0


def test_unordered_blob_schedules_rejected() -> None:
    """Blob schedules listed out of timeline order are rejected."""
    config = {
        "chainId": 1,
        "depositContractAddress": bytes(20),
        "activations": [["dencun", "time", 0], ["pectra", "time", 100]],
        "blobSchedules": [
            ["dencun", "time", 100, 6, 9, 5007716],
            ["pectra", "time", 0, 3, 6, 3338477],
        ],
    }
    with raises(ChainError, "config: activations or blob schedules are not ordered") as error:
        active_fork(config, 0, 150)
    assert error.value.code == 0


def test_repeated_fork_rejected() -> None:
    """A fork listed twice is rejected."""
    config = {
        "chainId": 1,
        "depositContractAddress": bytes(20),
        "activations": [["paris", "block", 0], ["paris", "block", 5]],
    }
    with raises(ChainError, "config: activations or blob schedules are not ordered") as error:
        active_fork(config, 0, 0)
    assert error.value.code == 0


def test_forks_at_one_block_accepted() -> None:
    """Petersburg at the block of Constantinople is in order, and Petersburg is active there."""
    config = {
        "chainId": 1,
        "depositContractAddress": bytes(20),
        "activations": [["constantinople", "block", 10], ["petersburg", "block", 10]],
    }
    assert active_fork(config, 10, 0) == "petersburg"
