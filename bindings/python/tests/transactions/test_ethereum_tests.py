"""Transactions against the transaction tests of ethereum/tests."""

from collections.abc import Iterator
from pathlib import Path

import pytest

from ethlib import JsonValue
from ethlib.execution import transactions
from json_values import as_object, as_str, load
from raising import raises_shape

from .expected_errors import expected_template

_REPO = Path(__file__).resolve().parents[4]
_FIXTURES = _REPO / "tests" / "execution" / "ethereum_tests" / "TransactionTests"

# The network of a fixture, and the case of the Lean fork type that it names.
FORK_OF_NETWORK = {
    "Frontier": "frontier",
    "Homestead": "homestead",
    "EIP150": "tangerineWhistle",
    "EIP158": "spuriousDragon",
    "Byzantium": "byzantium",
    "Constantinople": "constantinople",
    "ConstantinopleFix": "petersburg",
    "Istanbul": "istanbul",
    "Berlin": "berlin",
    "London": "london",
    "Paris": "paris",
    "Shanghai": "shapella",
    "Cancun": "dencun",
    # One result of ttWrongRLP/RLPgasLimitWithFirstZeros.json misspells Cancun.
    # The file has no other Cancun result, so the misspelt key is the Cancun one.
    "Cancnun": "dencun",
    "Prague": "pectra",
}

# The fixtures run on chain 1.
CHAIN_ID = 1

# The results that ethereum/tests rejects and EthLib accepts, by file and exception.
#
# The fixtures reject a gas limit of 2^64 and a gas limit times gas price above 2^256 - 1.
# The Yellow Paper (Berlin version, section 4.2) types the gas limit and gas price as scalars.
# Such a scalar is below 2^256.
# Section 6.2 of the paper computes the up-front cost in the naturals.
# It checks that cost against the balance.
# The same section checks the gas limit against the gas left in the block.
# So a block or the sender's balance rejects these transactions, and no rule rejects one alone.
# EIP-7825 caps the gas limit only from Fusaka, after the last fork of these fixtures.
# The suite asserts that EthLib accepts them, so that any change shows.
DISAGREEMENTS = {
    ("ttGasLimit/TransactionWithGasLimitOverflow64.json", "GASLIMIT_OVERFLOW"),
    ("ttGasLimit/TransactionWithGasLimitxPriceOverflow.json", "GASLIMIT_PRICE_PRODUCT_OVERFLOW"),
    ("ttEIP1559/GasLimitPriceProductOverflow.json", "GASLIMIT_PRICE_PRODUCT_OVERFLOW"),
    ("ttEIP1559/GasLimitPriceProductPlusOneOverflow.json", "GASLIMIT_PRICE_PRODUCT_OVERFLOW"),
    ("ttEIP1559/maxFeePerGas32BytesValue.json", "GASLIMIT_PRICE_PRODUCT_OVERFLOW"),
}

# The number of results in those files that EthLib accepts.
DISAGREEMENT_COUNT = 43


def _results() -> Iterator[tuple[str, str, str, bytes, dict[str, JsonValue]]]:
    """Every result of the fixtures, as its identifier, file, network, bytes and outcome."""
    for path in sorted(_FIXTURES.rglob("*.json")):
        relative = path.relative_to(_FIXTURES).as_posix()
        for name, fixture in as_object(load(path)).items():
            tx = bytes.fromhex(as_str(fixture, "txbytes").removeprefix("0x"))
            for network, outcome in sorted(as_object(fixture, "result").items()):
                yield f"{network}-{name}", relative, network, tx, as_object(outcome)


CASES = list(_results())
RESULTS = [
    pytest.param(path, network, tx, outcome, id=case_id)
    for case_id, path, network, tx, outcome in CASES
]


def _disagrees(path: str, outcome: dict[str, JsonValue]) -> bool:
    exception = as_str(outcome, "exception") if "exception" in outcome else ""
    return (path, exception.removeprefix("TransactionException.")) in DISAGREEMENTS


def test_counts() -> None:
    """The copy holds 210 files, 2,938 results, and each network of the fixtures."""
    assert len({path for _, path, _, _, _ in CASES}) == 210
    assert len(RESULTS) == 2938
    assert {network for _, _, network, _, _ in CASES} == set(FORK_OF_NETWORK)
    assert sum(_disagrees(path, outcome) for _, path, _, _, outcome in CASES) == DISAGREEMENT_COUNT


@pytest.mark.parametrize("path, network, tx, outcome", RESULTS)
def test_result(path: str, network: str, tx: bytes, outcome: dict[str, JsonValue]) -> None:
    """The checks reach the outcome of the fixture at its fork."""
    fork = FORK_OF_NETWORK[network]
    if _disagrees(path, outcome):
        transactions.check(fork, CHAIN_ID, tx)
    elif "exception" in outcome:
        intrinsic = int(as_str(outcome, "intrinsicGas"), 16)
        exception = as_str(outcome, "exception")
        template = expected_template(exception, fork, tx, CHAIN_ID, intrinsic or None)
        with raises_shape(ValueError, template):
            transactions.check(fork, CHAIN_ID, tx)
        # Where the fixture gives the intrinsic gas of a rejected transaction, it must agree.
        if intrinsic and not template.startswith(("decoding", "unsupportedType")):
            assert transactions.intrinsic_gas(fork, tx) == intrinsic
    else:
        checked = transactions.check(fork, CHAIN_ID, tx)
        assert checked.sender == bytes.fromhex(as_str(outcome, "sender").removeprefix("0x"))
        assert checked.intrinsic_gas == int(as_str(outcome, "intrinsicGas"), 16)
        tx_hash = bytes.fromhex(as_str(outcome, "hash").removeprefix("0x"))
        assert transactions.tx_hash(fork, tx) == tx_hash
