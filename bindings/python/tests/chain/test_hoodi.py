"""The active fork of Hoodi at the boundaries that its genesis file and the meta EIPs give."""

import json

import pytest

import archives
from ethlib.chain import ChainError, hoodi_active_fork
from ethlib.cryptography.keccak import keccak256
from ethlib.execution import blocks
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
# Commit: f47b12ce76f518c65223aa782e7defa3f8bf5e9e
TIMES = [
    (1_742_999_832, "dencun", "pectra"),
    (1_761_677_592, "pectra", "fusaka"),
    (1_762_365_720, "fusaka", "bpo1"),
    (1_762_955_544, "bpo1", "bpo2"),
]

# The Glamsterdam time of the genesis file, under the key "amsterdamTime".
#
# File: metadata/genesis.json
# Repository: eth-clients/hoodi
# Commit: 766d69ecc412b969d036535df8ef88e30e175113
#
# The Hoodi row of the "Activation" table of EIP-7773 gives the same time.
#
# File: EIPS/eip-7773.md
# Repository: ethereum/EIPs
# Commit: f47b12ce76f518c65223aa782e7defa3f8bf5e9e
GLAMSTERDAM = 1_797_361_944


def test_genesis_is_dencun() -> None:
    assert hoodi_active_fork(0, GENESIS_TIME) == "dencun"
    assert hoodi_active_fork(0, 0) == "dencun"


@pytest.mark.parametrize("timestamp, before, fork", TIMES)
def test_time_boundary(timestamp: int, before: str, fork: str) -> None:
    assert hoodi_active_fork(1, timestamp - 1) == before
    assert hoodi_active_fork(1, timestamp) == fork


def test_glamsterdam_is_last() -> None:
    """BPO2 holds until the Glamsterdam time of the genesis file, and Glamsterdam from it."""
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
