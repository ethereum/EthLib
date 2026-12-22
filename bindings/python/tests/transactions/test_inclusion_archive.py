"""The checks of a transaction against its block and the state, on the release blockchain tests."""

import re
from dataclasses import dataclass
from pathlib import Path

import pytest

from ethlib import JsonValue
from ethlib.execution import fees, transactions
from ethlib.serialization import rlp
from json_values import as_list, as_object, as_str, load

from .test_settlement_archive import (
    _address,
    _int,
    _int_or_zero,
    _price,
    _raw_transactions,
    runs_no_code,
)
from .test_transactions import CHAIN_ID, FORK_OF_NETWORK, names

ARCHIVE = "execution-specs/tests@v21.0.3/fixtures"

_ROOT = "fixtures/blockchain_tests"
_FORKS = [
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
    "cancun",
    "prague",
    "osaka",
]
SOURCES = [
    *(f"{_ROOT}/for_{fork}/frontier/validation" for fork in _FORKS),
    f"{_ROOT}/for_london/london/eip1559_fee_market_change",
    *(
        f"{_ROOT}/for_{fork}/ported_static/{test}"
        for fork in ("cancun", "prague", "osaka")
        for test in ("stEIP3607", "stTransactionTest")
    ),
    *(f"{_ROOT}/for_{fork}/cancun/eip4844_blobs/blob_txs" for fork in ("cancun", "osaka")),
    f"{_ROOT}/for_prague/prague/eip7623_increase_calldata_cost/transaction_validity",
    f"{_ROOT}/for_prague/prague/eip7702_set_code_tx",
    f"{_ROOT}/for_osaka/osaka/eip7825_transaction_gas_limit_cap",
]

pytestmark = pytest.mark.archive(ARCHIVE, *SOURCES)

# The error of each fixture exception that the checks against the block and the state raise.
#
# The exceptions of a transaction alone keep the rules of the transaction tests.
_RULES = {
    "GAS_ALLOWANCE_EXCEEDED": r"gasAllowanceExceeded",
    "INSUFFICIENT_ACCOUNT_FUNDS": r"insufficientBalance",
    # A frame transaction of EIP-8141 reports a wrong nonce with the nonce error of its own rules.
    "NONCE_MISMATCH_TOO_HIGH": r"nonceTooHigh|frameNonce .*NonceError\.tooHigh",
    "NONCE_MISMATCH_TOO_LOW": r"nonceTooLow|frameNonce .*NonceError\.tooLow",
    "NONCE_IS_MAX": r"nonceOverflow",
    "SENDER_NOT_EOA": r"senderNotEoa",
    "INSUFFICIENT_MAX_FEE_PER_GAS": r"insufficientMaxFeePerGas|frameFee",
    # A frame transaction that breaks a static rule of EIP-8141.
    # The fixtures also give this name to some faults of a signature, such as an arbitrary signer.
    "TYPE_6_INVALID_FRAME_FORMAT": r"frameDecoding|FrameError\.",
    # A signature lives in a proof frame of EIP-8141, so a bad one is a claim that fails.
    "TYPE_6_INVALID_SIGNATURE": r"frameExecution .*FrameInvalidity\.claimFailed",
    # A fee of a frame transaction of 2^128 or more.
    "GASPRICE_OVERFLOW": r"FrameError\.maxFeeOverflow",
    "PRIORITY_OVERFLOW": r"FrameError\.priorityFeeOverflow",
    # A frame transaction that is invalid once its frames run, by EIP-8141.
    "TYPE_6_INVALID_FRAME_EXECUTION": r"frameExecution",
    "INSUFFICIENT_MAX_FEE_PER_BLOB_GAS": r"insufficientMaxFeePerBlobGas",
    "TYPE_3_TX_MAX_BLOB_GAS_ALLOWANCE_EXCEEDED": r"blobGasLimitExceeded",
    "TYPE_3_TX_BLOB_COUNT_EXCEEDED": r"blobCountExceeded",
    "TYPE_3_TX_INVALID_BLOB_VERSIONED_HASH": r"invalidBlobVersionedHash",
    "TYPE_3_TX_ZERO_BLOBS": r"noBlobData",
    # From Amsterdam, the fixtures also give this name to an intrinsic gas above the EIP-7825 cap.
    # Why: the peer specification raises one error for both cases.
    "INTRINSIC_GAS_TOO_LOW": r"insufficientGas|intrinsicGasAboveLimit",
    "INTRINSIC_GAS_BELOW_FLOOR_GAS_COST": r"insufficientGas",
    # A frame gas sum of 2^64 or more exceeds the total cap of 2^32 - 1 (EIP-8141, Constraints).
    "GAS_LIMIT_EXCEEDS_MAXIMUM": r"gasLimitExceeded|\bFrameRule\.totalGasOverflow\b",
    "PRIORITY_GREATER_THAN_MAX_FEE_PER_GAS": r"priorityFeeGreaterThanMaxFee",
    "INITCODE_SIZE_EXCEEDED": r"initCodeTooLarge",
    # A typed transaction before the fork of its type does not decode.
    "TYPE_1_TX_PRE_FORK": r"unsupportedType \(type := 1\)",
    "TYPE_2_TX_PRE_FORK": r"unsupportedType \(type := 2\)",
    "TYPE_3_TX_PRE_FORK": r"unsupportedType \(type := 3\)",
    "TYPE_4_TX_PRE_FORK": r"unsupportedType \(type := 4\)",
    # A type 3 or type 4 transaction without a recipient does not decode.
    "TYPE_3_TX_CONTRACT_CREATION": r"decoding: ",
    "TYPE_4_TX_CONTRACT_CREATION": r"decoding: ",
}


def names_in_block(exception: str, message: str) -> bool:
    """Whether an error message of the checks against the block names a fixture exception."""
    kind, _, name = exception.partition(".")
    if kind != "TransactionException":
        return False
    if name in _RULES:
        return re.search(_RULES[name], message) is not None
    return names(exception, message)


def _scalar(value: int) -> bytes:
    return value.to_bytes((value.bit_length() + 7) // 8, "big")


@dataclass(slots=True)
class _Account:
    """An account that the test follows, with its storage as the fixture writes it."""

    nonce: int
    balance: int
    code: bytes
    storage: dict[str, str]


def _state(accounts: dict[bytes, _Account]) -> bytes:
    """The state in the form of the state root export: address, nonce, balance, code, storage."""
    state: list[rlp.Item] = []
    for address, a in accounts.items():
        storage: list[rlp.Item] = [
            [_int(k).to_bytes(32, "big"), _scalar(_int(v))] for k, v in a.storage.items()
        ]
        state.append([address, _scalar(a.nonce), _scalar(a.balance), a.code, storage])
    return rlp.encode(state)


def _accounts(fixture: JsonValue) -> dict[bytes, _Account]:
    return {
        _address(address): _Account(
            nonce=_int(as_str(a, "nonce")),
            balance=_int(as_str(a, "balance")),
            code=_address(as_str(a, "code")),
            storage={k: as_str(v) for k, v in as_object(a, "storage").items()},
        )
        for address, a in as_object(fixture, "pre").items()
    }


def _account(accounts: dict[bytes, _Account], address: bytes) -> _Account:
    return accounts.setdefault(address, _Account(nonce=0, balance=0, code=b"", storage={}))


def _run_block(fixture: JsonValue) -> tuple[int, str | None]:
    """Check the transactions of the first block in order, while none of them runs code.

    It returns the number of checked transactions and the message of the first rejection.
    """
    block = as_object(fixture, "blocks", 0)
    # An invalid block keeps its fields under `rlp_decoded`.
    decoded = as_object(block, "rlp_decoded") if "rlp_decoded" in block else block
    fork = FORK_OF_NETWORK[as_str(fixture, "network")]
    header = as_object(decoded, "blockHeader")
    coinbase = _address(as_str(header, "coinbase"))
    base_fee = _int_or_zero(header, "baseFeePerGas")
    accounts = _accounts(fixture)
    raw = _raw_transactions(bytes.fromhex(as_str(block, "rlp").removeprefix("0x")))
    excess = _int_or_zero(header, "excessBlobGas")
    gas_used = blob_gas_used = 0
    for index, (tx, data) in enumerate(zip(as_list(decoded, "transactions"), raw, strict=True)):
        try:
            included = transactions.check_in_block(
                fork,
                CHAIN_ID,
                data,
                _state(accounts),
                gas_limit=_int(as_str(header, "gasLimit")),
                gas_used=gas_used,
                blob_gas_used=blob_gas_used,
                base_fee=base_fee,
                excess_blob_gas=excess,
            )
        except ValueError as error:
            return index, str(error)
        assert included.sender == _address(as_str(tx, "sender"))
        assert included.gas_price == _price(tx, base_fee)
        if index + 1 == len(raw) or not runs_no_code(fixture, tx):
            # The next transactions, if any, read the state after a run of code.
            return index + 1, None
        # A transaction that runs no code leaves gas, nonces and balances that we can follow.
        gas = _int(as_str(tx, "gasLimit"))
        value = _int(as_str(tx, "value"))
        settled = transactions.settle(
            fork, data, base_fee, gas - transactions.intrinsic_gas(fork, data), 0
        )
        gas_used += settled.gas_used
        blob_gas_used += included.blob_gas_used
        sender = _account(accounts, included.sender)
        sender.nonce += 1
        sender.balance += settled.sender_refund - gas * included.gas_price - value
        if included.blob_gas_used:
            sender.balance -= fees.calculate_data_fee(fork, excess, data)
        _account(accounts, _address(as_str(tx, "to"))).balance += value
        _account(accounts, coinbase).balance += settled.priority_fee
    return len(raw), None


def _files(archive: Path, source: str) -> list[Path]:
    return sorted((archive / source).rglob("*.json"))


@pytest.mark.parametrize("source", SOURCES, ids=lambda s: s.removeprefix(f"{_ROOT}/"))
def test_inclusion(archive: Path, source: str) -> None:
    rejected = accepted = 0
    for path in _files(archive, source):
        for name, fixture in as_object(load(path)).items():
            if as_str(fixture, "network") not in FORK_OF_NETWORK:
                continue
            block = as_object(fixture, "blocks", 0)
            # A block without an exception expects none, which the empty string stands for.
            exception = block.get("expectException")
            expected = "" if exception is None else as_str(exception)
            if "rlp_decoded" not in block and "blockHeader" not in block:
                # The block itself does not decode, so no transaction reaches the checks.
                assert "BlockException.RLP_STRUCTURES_ENCODING" in expected.split("|")
                continue
            checked, error = _run_block(fixture)
            decoded = as_object(block, "rlp_decoded") if "rlp_decoded" in block else block
            if error is not None:
                # The first rejection is the exception of the fixture.
                assert expected, (name, error)
                assert any(names_in_block(e, error) for e in expected.split("|")), (
                    name,
                    expected,
                    error,
                )
                rejected += 1
            elif checked == len(as_list(decoded, "transactions")) and expected:
                # Every transaction passes, so the block fails for a reason of its own.
                assert any(e.startswith("BlockException.") for e in expected.split("|")), (
                    name,
                    expected,
                )
                accepted += 1
            else:
                accepted += 1
    assert rejected + accepted > 0
