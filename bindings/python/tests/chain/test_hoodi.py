"""The active fork of Hoodi at the boundaries that its genesis file and the meta EIPs give."""

import pytest

from ethlib.chain import ChainError, hoodi_active_fork
from raising import raises

# The genesis file activates every fork up to London at block 0.
# It activates Shapella and Dencun at time 0, so Hoodi starts at Dencun.
#
# File: metadata/genesis.json
# Repository: eth-clients/hoodi
# Commit: 615af5e5c734f1515f1ee1b9f935220bb2601b50
GENESIS_TIME = 1_742_212_800

# The first timestamp of each later fork, with the fork before it.
# The "Activation" tables of EIP-7600 and EIP-7607 give them.
# EIP-7607 gives BPO1 and BPO2 under "Blob Parameter Only Forks".
#
# Repository: ethereum/EIPs
# Commit: d44d2fd4d748a6b5620529e377349d865e9fc7f0
TIMES = [
    (1_742_999_832, "dencun", "pectra"),
    (1_761_677_592, "pectra", "fusaka"),
    (1_762_365_720, "fusaka", "bpo1"),
    (1_762_955_544, "bpo1", "bpo2"),
]

# The start of epoch 132352, the Glamsterdam time that EIP-7773 once gave Hoodi.
# At this commit, the Hoodi row of its "Activation" table is empty.
#
# File: EIPS/eip-7773.md
# Repository: ethereum/EIPs
# Commit: d44d2fd4d748a6b5620529e377349d865e9fc7f0
EIP_7773_OLD_GLAMSTERDAM = 1_793_036_568

# The Glamsterdam time of the genesis file, under the key "amsterdamTime".
#
# File: metadata/genesis.json
# Repository: eth-clients/hoodi
# Commit: 615af5e5c734f1515f1ee1b9f935220bb2601b50
GLAMSTERDAM = 1_797_361_944


def test_genesis_is_dencun() -> None:
    assert hoodi_active_fork(0, GENESIS_TIME) == "dencun"
    assert hoodi_active_fork(0, 0) == "dencun"


@pytest.mark.parametrize("timestamp, before, fork", TIMES)
def test_time_boundary(timestamp: int, before: str, fork: str) -> None:
    assert hoodi_active_fork(1, timestamp - 1) == before
    assert hoodi_active_fork(1, timestamp) == fork


def test_glamsterdam_is_last() -> None:
    """BPO2 holds at the old Glamsterdam time, and Glamsterdam from the time of the genesis file."""
    assert hoodi_active_fork(1, EIP_7773_OLD_GLAMSTERDAM) == "bpo2"
    assert hoodi_active_fork(1, GLAMSTERDAM - 1) == "bpo2"
    assert hoodi_active_fork(1, GLAMSTERDAM) == "glamsterdam"
    assert hoodi_active_fork(1, 2**64 - 1) == "glamsterdam"


def test_timestamp_out_of_range() -> None:
    """A timestamp of 2^64 is not a 64-bit number, so it fails with code 0."""
    with raises(ChainError, f"expected an int below {2**64}, got {2**64}") as error:
        hoodi_active_fork(0, 2**64)
    assert error.value.code == 0
