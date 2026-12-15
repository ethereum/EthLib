"""Header checks against consecutive fixture blocks and hand-made mutations."""

import json
import os
from itertools import pairwise
from pathlib import Path

import pytest

from ethlib.cryptography import ethash
from ethlib.cryptography.keccak import keccak256
from ethlib.execution import blocks
from ethlib.execution.pow import seal_hash
from ethlib.serialization import rlp
from raising import raises
from rlp_items import as_bytes, as_int, as_list

from .expected_errors import (
    BLOB_FORKS,
    GAS_PER_BLOB,
    expected_message,
    fork_schedule,
    has_reserve_price,
)
from .test_blocks import CASES, FORK_OF_NETWORK, _first_item

# The networks from Paris on, where the header checks apply.
AFTER_MERGE = {"Paris", "Shanghai", "Cancun", "Prague", "Osaka", "Amsterdam"}


def _pairs():
    """Each fixture block 0 after Paris, with the genesis block of its test."""
    by_test = {}
    for case in CASES:
        by_test.setdefault((case["source"], case["test"]), {})[case["block"]] = case
    for _, blocks_of_test in sorted(by_test.items()):
        if "genesis" in blocks_of_test and 0 in blocks_of_test:
            genesis, child = blocks_of_test["genesis"], blocks_of_test[0]
            if genesis["network"] in AFTER_MERGE:
                yield genesis, child


PAIRS = list(_pairs())


def _headers(pair):
    genesis, child = pair
    return (
        _first_item(bytes.fromhex(genesis["rlp"])),
        _first_item(bytes.fromhex(child["rlp"])),
        FORK_OF_NETWORK[genesis["network"]],
    )


PAIR_IDS = [f"{p[0]['network']}-{p[0]['test'][-50:]}" for p in PAIRS]


@pytest.mark.parametrize("pair", PAIRS, ids=PAIR_IDS)
def test_fixture_header_is_valid(pair) -> None:
    parent, header, fork = _headers(pair)
    blocks.validate_header(fork, fork, parent, header)


_INVALID_HEADER = "block invalid: "


def _mutated(header: bytes, index: int, value: bytes) -> bytes:
    fields = as_list(rlp.decode(header))
    fields[index] = value
    return rlp.encode(fields)


# Field positions in the header list: gas limit 9, gas used 10, timestamp 11, extra data 12.
# Each fault names the values of the failed check, read from the parent and the header.
@pytest.mark.parametrize(
    "index,value,code,fault",
    [
        # Timestamp 0, not after the parent.
        (11, b"", 206, "timestampNotAfterParent (timestamp := 0) (parentTimestamp := {stamp})"),
        # 33 bytes of extra data.
        (12, b"\x00" * 33, 208, "extraDataTooLong (size := 33)"),
        # Gas used above the gas limit.
        (
            10,
            (2**63).to_bytes(8, "big"),
            203,
            "gasUsedAboveLimit (gasUsed := 9223372036854775808) (gasLimit := {limit})",
        ),
        # A gas limit far above the parent's.
        (
            9,
            (2**40).to_bytes(6, "big"),
            204,
            "invalidGasLimit (gasLimit := 1099511627776) (parentGasLimit := {parent_limit})",
        ),
        # A nonce of 1, where Paris asks for 8 zero bytes.
        (14, bytes(7) + b"\x01", 210, "nonzeroNonce (nonce := 0x0000000000000001)"),
        # A parent hash of 32 zero bytes, not the hash of the parent's header.
        (
            0,
            bytes(32),
            212,
            "wrongParentHash (expected := some 0x{parent_hash}) (actual := 0x{zero})",
        ),
    ],
)
def test_mutated_header_is_invalid(index: int, value: bytes, code: int, fault: str) -> None:
    parent, header, fork = _headers(PAIRS[0])
    old, new = as_list(rlp.decode(parent)), as_list(rlp.decode(header))
    fault = fault.format(
        stamp=as_int(old[11]),
        limit=as_int(new[9]),
        parent_limit=as_int(old[9]),
        parent_hash=keccak256(parent).hex(),
        zero=bytes(32).hex(),
    )
    with raises(blocks.BlockError, _INVALID_HEADER + fault) as error:
        blocks.validate_header(fork, fork, parent, _mutated(header, index, value))
    assert error.value.code == code


_INVALID = json.loads(
    (
        Path(__file__).resolve().parents[4]
        / "tests"
        / "execution"
        / "blocks"
        / "invalid_headers.json"
    ).read_text()
)


@pytest.mark.parametrize(
    "case",
    _INVALID,
    ids=[f"{c['network']}-{c['test'].split('::')[-1][:70]}-{c['block']}" for c in _INVALID],
)
def test_fixture_invalid_header(case) -> None:
    fork = FORK_OF_NETWORK[case["network"]]
    blobs = fork in BLOB_FORKS
    message = expected_message(
        case["exception"],
        bytes.fromhex(case["parent"]),
        bytes.fromhex(case["header"]),
        fork_schedule(fork) if blobs else None,
        blobs and has_reserve_price(fork),
    )
    with raises(blocks.BlockError, message) as error:
        blocks.validate_header(
            fork, fork, bytes.fromhex(case["parent"]), bytes.fromhex(case["header"])
        )
    # The first failed check is the one that the fixture names.
    assert error.value.code in case["codes"]


def test_invalid_headers_cover_each_check() -> None:
    assert {code for c in _INVALID for code in c["codes"]} == {202, 204, 205}


# EIP-7934: from Fusaka, the RLP form of a block has at most 10 MiB minus 2 MiB.
MAX_RLP_BLOCK_SIZE = 10_485_760 - 2_097_152


def _block_of_size(size: int) -> bytes:
    """A Fusaka fixture block whose one transaction is a byte string sized to give `size` bytes."""
    case = next(c for c in CASES if c["network"] == "Osaka")
    fields = as_list(rlp.decode(bytes.fromhex(case["rlp"])))
    filler = size
    while True:
        fields[1] = [b"\x02" + b"\x00" * filler]
        block = rlp.encode(fields)
        if len(block) == size:
            return block
        filler -= len(block) - size


def test_block_at_size_limit_is_valid() -> None:
    blocks.validate_size("fusaka", _block_of_size(MAX_RLP_BLOCK_SIZE))


def test_block_above_size_limit_is_invalid() -> None:
    with raises(
        blocks.BlockError,
        "block invalid: blockTooLarge (size := 8388609)",
    ) as error:
        blocks.validate_size("fusaka", _block_of_size(MAX_RLP_BLOCK_SIZE + 1))
    assert error.value.code == 214


def test_size_limit_starts_at_fusaka() -> None:
    # The same oversized block passes at Pectra, which has no size limit.
    block = _block_of_size(MAX_RLP_BLOCK_SIZE + 1)
    case = next(c for c in CASES if c["network"] == "Prague")
    fields = as_list(rlp.decode(bytes.fromhex(case["rlp"])))
    fields[1] = as_list(rlp.decode(block))[1]
    blocks.validate_size("pectra", rlp.encode(fields))


def test_paris_header_fails_the_difficulty_before_paris() -> None:
    # A Paris header has the 16 fields of London, so it decodes at London too.
    # Its difficulty is 0, below the minimum of 131,072 that London asks.
    paris = next(p for p in PAIRS if p[0]["network"] == "Paris")
    parent, header, _ = _headers(paris)
    with raises(
        blocks.BlockError,
        "block invalid: wrongDifficulty (expected := 131072) (actual := 0)",
    ) as error:
        blocks.validate_header("london", "london", parent, header)
    assert error.value.code == 215


def _chain_pairs():
    """Each pair of consecutive fixture blocks of one test, at every fork."""
    by_test = {}
    for case in CASES:
        by_test.setdefault((case["source"], case["test"]), []).append(case)
    for cases in by_test.values():
        order = {"genesis": -1}
        cases = sorted(cases, key=lambda c: order.get(c["block"], c["block"]))
        for parent, child in pairwise(cases):
            if parent["block"] == "genesis" or child["block"] == parent["block"] + 1:
                yield parent, child


CHAIN_PAIRS = list(_chain_pairs())


@pytest.mark.parametrize(
    "pair",
    CHAIN_PAIRS,
    ids=[f"{p[0]['network']}-{p[0]['test'][-40:]}-{p[1]['block']}" for p in CHAIN_PAIRS],
)
def test_fixture_chain_passes_the_header_checks(pair) -> None:
    # The fixtures run without proof of work, so every check but the seal applies.
    parent, header, fork = _headers(pair)
    blocks.check_header(fork, fork, parent, header)


def test_chain_pairs_cover_every_fork() -> None:
    assert {p[0]["network"] for p in CHAIN_PAIRS} == set(FORK_OF_NETWORK)


def test_wrong_difficulty_before_paris_is_rejected() -> None:
    # A Frontier block with its difficulty raised by one fails the difficulty rule.
    pair = next(p for p in CHAIN_PAIRS if p[0]["network"] == "Frontier")
    parent, header, fork = _headers(pair)
    difficulty = as_int(rlp.decode(header), 7) + 1
    with raises(
        blocks.BlockError,
        "block invalid: wrongDifficulty (expected := 131136) (actual := 131137)",
    ) as error:
        blocks.check_header(
            fork, fork, parent, _mutated(header, 7, difficulty.to_bytes(8, "big").lstrip(b"\x00"))
        )
    assert error.value.code == 215


@pytest.mark.skipif(
    os.environ.get("ETHLIB_SLOW_VECTORS") != "1", reason="the Ethash cache of epoch 0, run weekly"
)
def test_unsealed_header_fails_the_proof_of_work() -> None:
    # The fixtures carry no proof of work, so the full check rejects them before Paris.
    pair = next(p for p in CHAIN_PAIRS if p[0]["network"] == "Frontier")
    parent, header, fork = _headers(pair)
    # Ethash gives a mix digest that the header does not hold.
    fields = as_list(rlp.decode(header))
    number = as_int(fields[8])
    mix, _ = ethash.hashimoto_light(
        ethash.dataset_size(number),
        ethash.cache(number),
        seal_hash(fork, header),
        as_bytes(fields[14]),
    )
    with raises(
        blocks.BlockError,
        "block invalid: proofOfWork "
        "(EthLib.Execution.Blocks.PowError.wrongMixDigest "
        f"(expected := 0x{mix.hex()}) (actual := 0x{as_bytes(fields[13]).hex()}))",
    ) as error:
        blocks.validate_header(fork, fork, parent, header)
    assert error.value.code == 216


# A BPO2 parent with 50,000,000 excess blob gas and 21 blobs, and its first Amsterdam child.
# EIP-8135 sets target 14 and maximum 21 at BPO2; EthLib keeps them for the forks after it.
PARENT_EXCESS = 50_000_000
PARENT_BLOB_GAS_USED = 21 * GAS_PER_BLOB
# EIP-4844, Header extension: the excess plus the blob gas used, less the target of 14 blobs.
# The reserve price of EIP-7918 adds 21 * (21 - 14) / 21 = 7 blobs too, so both rules agree.
# That is 50,000,000 + 7 * 131,072.
CHILD_EXCESS = 50_917_504


def _bpo2_to_amsterdam(child_excess: int) -> tuple[bytes, bytes]:
    """An Amsterdam fixture pair, its parent cut to the 21 fields of BPO2 and given blob gas."""
    genesis, child = next(
        p for p in PAIRS if p[0]["network"] == "Amsterdam" and "no_coinbase" in p[0]["test"]
    )
    old = as_list(rlp.decode(_first_item(bytes.fromhex(genesis["rlp"]))))
    new = as_list(rlp.decode(_first_item(bytes.fromhex(child["rlp"]))))
    # Amsterdam adds the block access list hash and the slot number after the 21 fields.
    old = old[:21]
    old[17] = PARENT_BLOB_GAS_USED.to_bytes(3, "big")
    old[18] = PARENT_EXCESS.to_bytes(4, "big")
    parent = rlp.encode(old)
    new[0] = keccak256(parent)
    new[18] = child_excess.to_bytes(4, "big").lstrip(b"\x00")
    return parent, rlp.encode(new)


def test_bpo2_parent_excess_carries_into_amsterdam() -> None:
    """The first Amsterdam header takes its excess blob gas from the BPO2 parent's fields."""
    parent, header = _bpo2_to_amsterdam(CHILD_EXCESS)
    blocks.validate_header("bpo2", "glamsterdam", parent, header)


def test_bpo2_parent_excess_is_not_dropped() -> None:
    """A child that counts the parent's excess as 0 carries 7 blobs of excess and is rejected."""
    parent, header = _bpo2_to_amsterdam(7 * GAS_PER_BLOB)
    with raises(
        blocks.BlockError,
        f"block invalid: wrongExcessBlobGas (expected := {CHILD_EXCESS}) (actual := 917504)",
    ) as error:
        blocks.validate_header("bpo2", "glamsterdam", parent, header)
    assert error.value.code == 202
