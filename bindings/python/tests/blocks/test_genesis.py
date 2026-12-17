"""The genesis blocks of the blockchain tests and of mainnet, through the bindings."""

import json

import pytest

import archives
from ethlib.cryptography.keccak import keccak256
from ethlib.errors import BlockError
from ethlib.execution import blocks
from ethlib.serialization import rlp
from parity.runners import genesis_of
from raising import raises
from rlp_items import as_bytes, as_list
from transactions.test_transactions import FORK_OF_NETWORK

CASES = json.loads((archives.REPO / "tests" / "execution" / "blocks" / "genesis.json").read_text())
MAINNET = archives.REPO / "tests" / "execution" / "genesis" / "mainnet.json"
HASHES = (
    archives.REPO
    / "tests"
    / "execution"
    / "ethereum_tests"
    / "BasicTests"
    / "genesishashestest.json"
)


@pytest.mark.parametrize("case", CASES, ids=lambda case: case["network"])
def test_genesis_of_each_fork(case) -> None:
    fork = FORK_OF_NETWORK[case["network"]]
    block = genesis_of(fork, case["genesisBlockHeader"], case["pre"])
    assert block.hex() == case["genesisRLP"]
    assert (
        "0x" + keccak256(rlp.encode(as_list(rlp.decode(block))[0])).hex()
        == case["genesisBlockHeader"]["hash"]
    )


def test_mainnet() -> None:
    genesis = json.loads(MAINNET.read_text())
    expected = json.loads(HASHES.read_text())
    block = blocks.genesis_block_of_file("frontier", genesis)
    assert block.hex() == expected["genesis_rlp_hex"]
    assert as_bytes(rlp.decode(block), 0, 3).hex() == expected["genesis_state_root"]
    assert keccak256(rlp.encode(as_list(rlp.decode(block))[0])).hex() == expected["genesis_hash"]


def test_fields_that_do_not_decode() -> None:
    # A nonce of 9 bytes is not a header nonce, so the fields do not read, with code 0.
    with raises(BlockError, "expected 8 bytes, got 9") as error:
        blocks.genesis_block(
            "frontier",
            rlp.encode([]),
            coinbase=bytes(20),
            difficulty=1,
            gas_limit=5000,
            timestamp=0,
            extra_data=b"",
            mix_hash=bytes(32),
            nonce=bytes(9),
        )
    assert error.value.code == 0


# A small genesis file with one account that has a nonce, code and storage.
SMALL = {
    "config": {"chainId": 1},
    "coinbase": "0x" + "11" * 20,
    "difficulty": "0x20000",
    "gasLimit": "0x1388",
    "timestamp": "1234",
    "extraData": "0xabcd",
    "mixHash": "0x" + "22" * 32,
    "nonce": "0x42",
    "alloc": {
        "0x" + "AB" * 20: {
            "balance": "1000",
            "nonce": "0x7",
            "code": "0x6000",
            "storage": {"0x01": "0x2a"},
        },
    },
}


def test_file_with_code_storage_and_nonce() -> None:
    # The file gives the same block as the fields and the state passed one by one.
    account = [bytes([0xAB] * 20), b"\x07", (1000).to_bytes(2, "big"), b"\x60\x00"]
    state = rlp.encode([[*account, [[(1).to_bytes(32, "big"), b"\x2a"]]]])
    by_fields = blocks.genesis_block(
        "london",
        state,
        coinbase=bytes([0x11] * 20),
        difficulty=0x20000,
        gas_limit=0x1388,
        timestamp=1234,
        extra_data=bytes([0xAB, 0xCD]),
        mix_hash=bytes([0x22] * 32),
        nonce=(0x42).to_bytes(8, "big"),
    )
    assert blocks.genesis_block_of_file("london", SMALL) == by_fields


@pytest.mark.parametrize(
    ("change", "message"),
    [
        ({"alloc": None}, "alloc: missing"),
        ({"difficulty": None}, "difficulty: missing"),
        ({"extraData": "0xabc"}, "extraData: odd number of hex digits"),
        ({"extraData": "0xzz"}, "extraData: not a hex digit"),
        ({"number": "0x1"}, "number: not 0 at genesis"),
        ({"parentHash": "0x" + "01" * 32}, "parentHash: not 0 at genesis"),
        (
            {"parentBeaconBlockRoot": "0x" + "01" * 32},
            "parentBeaconBlockRoot: not 0 at genesis",
        ),
        ({"mixhash": "0x" + "33" * 32}, "mixHash: differs from mixhash"),
        (
            {"alloc": {"0x" + "ab" * 20: {"storage": {"0x01": "0x05", "0x0001": "0x02"}}}},
            "alloc.0x" + "ab" * 20 + ".storage: a key is given twice",
        ),
        ({"gasLimit": "0x10000000000000000"}, "gasLimit: not below 2^64"),
        ({"nonce": "0x10000000000000000"}, "nonce: not below 2^64"),
        ({"gasLimit": "0xzz"}, "gasLimit: not a hex digit"),
        ({"gasLimit": 1.5}, "gasLimit: not a natural number"),
        (
            {"alloc": {"0x" + "ab" * 20: {}, "0x" + "AB" * 20: {}}},
            "alloc: address 0x" + "ab" * 20 + " is given twice",
        ),
        (
            {"alloc": {"0x" + "ab" * 20: {"balance": "ten"}}},
            "alloc.0x" + "ab" * 20 + ".balance: not a number",
        ),
    ],
)
def test_file_that_does_not_read(change: dict, message: str) -> None:
    # A file that does not read is refused with code 0, and the message names the field.
    with raises(BlockError, message) as error:
        blocks.genesis_block_of_file("london", SMALL | change)
    assert error.value.code == 0


def test_file_with_lenient_forms() -> None:
    # Keys and words in hex without 0x read as with it.
    # A missing nonce, timestamp or extra data reads as 0 or empty.
    # A JSON number of natural value reads as that number, with or without a fraction.
    lenient = SMALL | {
        "difficulty": 131072.0,
        "gasLimit": 5000,
        "nonce": None,
        "timestamp": None,
        "extraData": None,
        "number": "0x0",
        "gasUsed": "0x0",
        "parentHash": "0x" + "00" * 32,
        "alloc": {
            "AB" * 20: {
                "balance": "0x3e8",
                "nonce": "7",
                "code": "0x6000",
                "storage": {"01": "2a"},
            },
        },
    }
    plain = SMALL | {"nonce": "0x0", "timestamp": "0", "extraData": ""}
    assert blocks.genesis_block_of_file("london", lenient) == blocks.genesis_block_of_file(
        "london", plain
    )


def test_file_with_slot_number() -> None:
    # The slot number of the file goes into the genesis header of Glamsterdam.
    zero = blocks.genesis_block_of_file("glamsterdam", SMALL)
    five = blocks.genesis_block_of_file("glamsterdam", SMALL | {"slotNumber": "0x5"})
    assert zero != five
    assert as_list(rlp.decode(five), 0)[-1] == b"\x05"
