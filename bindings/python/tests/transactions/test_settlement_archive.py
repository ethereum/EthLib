"""The settlement of the gas against the blockchain tests of the release archive."""

from pathlib import Path

import pytest

import rlp_items
from ethlib import JsonValue
from ethlib.execution import fees, transactions
from ethlib.serialization import rlp
from json_values import as_list, as_object, as_str, load
from raising import raises

from .test_transactions import FORK_OF_NETWORK

ARCHIVE = "execution-specs/tests@v21.0.3/fixtures"

# A block qualifies when no transaction runs code.
# So the gas left is the gas limit minus the intrinsic gas, and the refund counter is 0.
#
# These directories hold such blocks:
# - plain transfers
# - the call data floor of EIP-7623
# - the blob fees of EIP-4844
_ROOT = "fixtures/blockchain_tests"
_EARLY = [
    "frontier",
    "homestead",
    "tangerinewhistle",
    "spuriousdragon",
    "byzantium",
    "constantinoplefix",
    "istanbul",
    "berlin",
    "london",
    "paris",
    "shanghai",
]
SOURCES = [
    *(
        f"{_ROOT}/for_{fork}/frontier/{test}"
        for fork in _EARLY
        for test in ("validation", "eip2681_limit_account_nonce")
    ),
    *(f"{_ROOT}/for_{fork}/frontier/validation" for fork in ("cancun", "prague", "osaka")),
    *(f"{_ROOT}/for_{fork}/ported_static/stTransactionTest" for fork in ("cancun", "prague")),
    *(f"{_ROOT}/for_{fork}/cancun/eip4844_blobs" for fork in ("cancun", "prague", "osaka")),
    *(f"{_ROOT}/for_{fork}/prague/eip7623_increase_calldata_cost" for fork in ("prague", "osaka")),
]

pytestmark = pytest.mark.archive(ARCHIVE, *SOURCES)

# The precompiles up to Osaka, which run code without having any.
_PRECOMPILES = {i.to_bytes(20, "big") for i in [*range(1, 0x12), 0x100]}

# The block reward in wei before Paris, which the beneficiary also receives.
#
# It is 5 ether in the Yellow Paper, and 3 from Byzantium by EIP-649.
# It is 2 from Constantinople by EIP-1234.
# EIP-3675 ends it at Paris.
_REWARD = {
    "Frontier": 5,
    "Homestead": 5,
    "TangerineWhistle": 5,
    "SpuriousDragon": 5,
    "Byzantium": 3,
    "ConstantinopleFix": 2,
    "Istanbul": 2,
    "Berlin": 2,
    "London": 2,
}


def _int(value: str) -> int:
    return int(value, 16)


def _address(value: str) -> bytes:
    return bytes.fromhex(value.removeprefix("0x"))


def _int_or_zero(value: dict[str, JsonValue], field: str) -> int:
    """The integer of a hexadecimal field, or 0 when the object lacks the field."""
    return _int(as_str(value, field)) if field in value else 0


def runs_no_code(fixture: JsonValue, tx: JsonValue) -> bool:
    """Whether a transaction calls an account without code, which is no precompile."""
    # A transaction that creates a contract has no recipient, or an empty one.
    recipient = as_object(tx).get("to")
    to = _address("0x" if recipient is None else as_str(recipient))
    if not to or _int(as_str(tx, "type")) == 4 or to in _PRECOMPILES:
        return False
    pre = as_object(fixture, "pre")
    code = {_address(a): as_str(account, "code") for a, account in pre.items()}
    return code.get(to, "0x") in ("", "0x")


def _plain(fixture: JsonValue, block: JsonValue) -> bool:
    """Whether a valid block has transactions, and none of them runs code."""
    if "expectException" in as_object(block) or not as_list(block, "transactions"):
        return False
    return all(runs_no_code(fixture, tx) for tx in as_list(block, "transactions"))


def _price(tx: JsonValue, base_fee: int) -> int:
    """The price per gas of EIP-1559: the gas price, or the base fee plus the capped tip."""
    if "gasPrice" in as_object(tx):
        return _int(as_str(tx, "gasPrice"))
    max_fee = _int(as_str(tx, "maxFeePerGas"))
    return min(_int(as_str(tx, "maxPriorityFeePerGas")), max_fee - base_fee) + base_fee


def _raw_transactions(block: bytes) -> list[bytes]:
    """The bytes of each transaction of a block: a typed one as is, a legacy one encoded."""
    return [
        t if isinstance(t, bytes) else rlp.encode(t)
        for t in rlp_items.as_list(rlp.decode(block), 1)
    ]


def _check_block(fixture: JsonValue) -> int:
    block = as_object(fixture, "blocks", 0)
    network = as_str(fixture, "network")
    fork = FORK_OF_NETWORK[network]
    header = as_object(block, "blockHeader")
    coinbase = _address(as_str(header, "coinbase"))
    base_fee = _int_or_zero(header, "baseFeePerGas")
    excess = _int_or_zero(header, "excessBlobGas")
    pre = as_object(fixture, "pre")
    balances = {_address(a): _int(as_str(account, "balance")) for a, account in pre.items()}
    cumulative = 0
    raw = _raw_transactions(bytes.fromhex(as_str(block, "rlp").removeprefix("0x")))
    block_transactions = as_list(block, "transactions")
    for tx, data, receipt in zip(block_transactions, raw, as_list(block, "receipts"), strict=True):
        gas = _int(as_str(tx, "gasLimit"))
        gas_left = gas - transactions.intrinsic_gas(fork, data)
        settled = transactions.settle(fork, data, base_fee, gas_left, 0)
        # The gas used is the step of the cumulative gas of the receipts.
        assert settled.gas_used == _int(as_str(receipt, "cumulativeGasUsed")) - cumulative
        cumulative += settled.gas_used
        # The wei of the gas limit split exactly, at the price of EIP-1559.
        price = _price(tx, base_fee)
        assert settled.sender_refund + settled.priority_fee + settled.burned == gas * price
        assert settled.burned == settled.gas_used * base_fee
        sender, to = _address(as_str(tx, "sender")), _address(as_str(tx, "to"))
        is_blob = _int(as_str(tx, "type")) == 3
        blob_fee = fees.calculate_data_fee(fork, excess, data) if is_blob else 0
        value = _int(as_str(tx, "value"))
        balances[sender] = balances.get(sender, 0) - gas * price - blob_fee - value
        balances[to] = balances.get(to, 0) + value
        balances[sender] += settled.sender_refund
        balances[coinbase] = balances.get(coinbase, 0) + settled.priority_fee
    assert cumulative == _int(as_str(header, "gasUsed"))
    # No block here has an ommer, whose reward would change the beneficiary's balance.
    assert not as_list(block, "uncleHeaders")
    balances[coinbase] = balances.get(coinbase, 0) + _REWARD.get(network, 0) * 10**18
    withdrawals = as_list(block, "withdrawals") if "withdrawals" in block else []
    for withdrawal in withdrawals:
        address = _address(as_str(withdrawal, "address"))
        balances[address] = balances.get(address, 0) + _int(as_str(withdrawal, "amount")) * 10**9
    post_state = as_object(fixture, "postState")
    post = {_address(a): _int(as_str(account, "balance")) for a, account in post_state.items()}
    for address in {
        coinbase,
        *(_address(as_str(tx, "sender")) for tx in block_transactions),
        *(_address(as_str(tx, "to")) for tx in block_transactions),
    }:
        # An account that leaves the state holds nothing.
        assert post.get(address, 0) == balances.get(address, 0), address.hex()
    return len(block_transactions)


def _files(archive: Path, source: str) -> list[Path]:
    return sorted((archive / source).rglob("*.json"))


@pytest.mark.parametrize("source", SOURCES, ids=lambda s: s.removeprefix(f"{_ROOT}/"))
def test_settlement(archive: Path, source: str) -> None:
    checked = 0
    for path in _files(archive, source):
        for fixture in as_object(load(path)).values():
            if as_str(fixture, "network") not in FORK_OF_NETWORK:
                continue
            if len(as_list(fixture, "blocks")) != 1:
                continue
            if _plain(fixture, as_list(fixture, "blocks")[0]):
                checked += _check_block(fixture)
    # Every directory holds at least one such block.
    assert checked > 0


def test_settle_rejects(archive: Path) -> None:
    source = f"{_ROOT}/for_prague/prague/eip7623_increase_calldata_cost"
    fixture = next(iter(as_object(load(archive / source / "eip_mainnet/eip_7623.json")).values()))
    block = as_object(fixture, "blocks", 0)
    tx = _raw_transactions(bytes.fromhex(as_str(block, "rlp").removeprefix("0x")))[0]
    first = as_list(block, "transactions")[0]
    gas, max_fee = _int(as_str(first, "gasLimit")), _price(first, 0)
    # No block accepts these inputs:
    # - a maximum fee below the base fee
    # - more gas left than the gas limit
    # - a base fee before London
    for fork, base_fee, gas_left, message in [
        ("pectra", max_fee + 1, 0, "the price per gas is below the base fee"),
        ("pectra", 0, gas + 1, "the gas left is above the gas limit"),
        ("berlin", 1, 0, "a fork before london has no base fee"),
    ]:
        with raises(transactions.TransactionError, message) as error:
            transactions.settle(fork, tx, base_fee, gas_left, 0)
        assert error.value.code == 0
