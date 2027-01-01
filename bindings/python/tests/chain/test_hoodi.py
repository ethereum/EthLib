"""The active fork and fork IDs of Hoodi, at the boundaries of its genesis file and the EIPs."""

import json

import pytest

import archives
from ethlib.chain import ChainError, hoodi_active_fork
from ethlib.cryptography.keccak import keccak256
from ethlib.execution import blocks
from ethlib.networking import forkid
from ethlib.serialization import rlp
from raising import raises
from rlp_items import as_list

# The genesis file activates every fork up to London at block 0.
# It activates Shapella and Dencun at time 0, so Hoodi starts at Dencun.
#
# File: metadata/genesis.json
# Repository: eth-clients/hoodi
# Commit: 766d69ecc412b969d036535df8ef88e30e175113
GENESIS_TIME = 1_742_212_800

# The first timestamp of each later fork, with the fork before it.
# The "Activation" tables of EIP-7600 and EIP-7607 give them.
# EIP-7607 gives BPO1 and BPO2 under "Blob Parameter Only Forks".
#
# Repository: ethereum/EIPs
# Commit: edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d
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
# Commit: edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d
EIP_7773_OLD_GLAMSTERDAM = 1_793_036_568

# The Glamsterdam time of the genesis file, under the key "amsterdamTime".
#
# File: metadata/genesis.json
# Repository: eth-clients/hoodi
# Commit: 766d69ecc412b969d036535df8ef88e30e175113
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


# The genesis file of Hoodi, and the genesis hash that the network publishes.
#
# Files: metadata/genesis.json, README.md
# Repository: eth-clients/hoodi
# Commit: 766d69ecc412b969d036535df8ef88e30e175113
FILES = archives.REPO / "tests" / "execution" / "hoodi"
GENESIS = json.loads((FILES / "genesis.json").read_text())
PUBLISHED_GENESIS_HASH = "bbe312868b376a3001692a646dd2d7d1e4406380dfd86b98aa8a34d1557c971b"


def test_genesis_hash_is_the_published_one() -> None:
    # Hoodi starts at Dencun, so its genesis header has the fields of Shapella and Dencun.
    block = blocks.genesis_block_of_file("dencun", GENESIS)
    assert keccak256(rlp.encode(as_list(rlp.decode(block))[0])).hex() == PUBLISHED_GENESIS_HASH


# The fork hash of Hoodi at each fork from Dencun to BPO2.
# EIP-7910 gives Dencun and Pectra in "Hoodi Cancun Config" and "Hoodi Prague Config".
# EIP-7607 gives Fusaka, BPO1 and BPO2 in its "Activation" tables.
#
# Repository: ethereum/EIPs
# Commit: edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d
FORK_HASHES = ["bef71d30", "0929e24e", "e7e0e7ff", "3893353e", "23aa1351"]


def test_fork_ids() -> None:
    """Each head from genesis to BPO2 has the published fork hash and the next fork time."""
    starts = [GENESIS_TIME] + [time for time, _, _ in TIMES]
    following = [time for time, _, _ in TIMES] + [GLAMSTERDAM]
    for index, (start, fork_hash, fork_next) in enumerate(
        zip(starts, FORK_HASHES, following, strict=True)
    ):
        # The genesis block is block 0, and every later head is at block 1 or more.
        number = 0 if index == 0 else 1
        assert forkid.hoodi_fork_id(number, start) == (bytes.fromhex(fork_hash), fork_next)
        assert forkid.hoodi_fork_id(1, fork_next - 1) == (bytes.fromhex(fork_hash), fork_next)
    # From Glamsterdam, the last fork, no next fork is known.
    assert forkid.hoodi_fork_id(1, GLAMSTERDAM)[1] == 0
