"""The trace of a transaction in the lines of EIP-3155."""

import json

import pytest

from ethlib import JsonValue
from ethlib.cryptography.keccak import keccak256
from ethlib.cryptography.secp256k1 import address, sign
from ethlib.execution import evm, transactions
from ethlib.serialization import rlp
from json_values import as_object, as_str, parse
from raising import raises

from .test_check_order import KEY, OTHER, _fee_market, _int
from .test_typed import ENV

# The sender holds 1 ether, and the account it calls runs PUSH1 0x40.
STATE = rlp.encode(
    [[address(KEY), b"", _int(10**18), b"", []], [OTHER, b"", b"", bytes.fromhex("6040"), []]]
)

# A transfer of 1 wei with a gas limit of 100000, so the frame starts with 79000 gas.
TX = _fee_market(1, 100_000)

NONCE_TOO_HIGH = 206


def _nonce_one() -> bytes:
    """The transfer of the trace, with nonce 1 where the sender has nonce 0."""
    fields = [_int(1), _int(1), _int(1), _int(10), _int(100_000), OTHER, _int(1), b"", []]
    signature = sign(KEY, keccak256(b"\x02" + rlp.encode(fields)))
    r, s, v = signature[:32], signature[32:64], signature[64]
    return b"\x02" + rlp.encode(fields + [_int(v), r.lstrip(b"\0"), s.lstrip(b"\0")])


def test_push_then_stop() -> None:
    """PUSH1 gives one line, the STOP past the end of the code another, then the summary."""
    lines = transactions.trace_eip3155("pectra", 1, TX, STATE, ENV)
    run = transactions.run("pectra", 1, TX, STATE, ENV)
    assert lines == [
        '{"pc":0,"op":96,"gas":"0x13498","gasCost":"0x3","memSize":0,"stack":[],"depth":1,'
        '"returnData":"0x","refund":0,"opName":"PUSH1"}',
        '{"pc":2,"op":0,"gas":"0x13495","gasCost":"0x0","memSize":0,"stack":["0x40"],"depth":1,'
        '"returnData":"0x","refund":0,"opName":"STOP"}',
        '{"stateRoot":"0x'
        + run.state_root.hex()
        + '","output":"0x","gasUsed":"'
        + hex(run.gas_used)
        + '","pass":true,"fork":"pectra"}',
    ]


def test_lines_are_json() -> None:
    """Each line is one JSON object, and the summary reports the success."""
    lines = transactions.trace_eip3155("pectra", 1, TX, STATE, ENV)
    objects = [json.loads(line) for line in lines]
    keys = ["pc", "op", "gas", "gasCost", "memSize", "stack", "depth", "returnData", "refund"]
    assert [list(o) for o in objects[:-1]] == [[*keys, "opName"]] * 2
    assert list(objects[-1]) == ["stateRoot", "output", "gasUsed", "pass", "fork"]
    assert objects[-1]["pass"] is True


def test_nonce_too_high_refused() -> None:
    """A transaction that may not enter the block gets no trace, but the error of the block."""
    with raises(transactions.TransactionError, "nonceTooHigh (expected := 0) (nonce := 1)") as e:
        transactions.trace_eip3155("pectra", 1, _nonce_one(), STATE, ENV)
    assert e.value.code == NONCE_TOO_HIGH


def test_transfer_has_only_summary() -> None:
    """A transfer to an account without code runs no step, so only the summary remains."""
    tx = _fee_market(1, 21_000)
    plain = rlp.encode([[address(KEY), b"", _int(10**18), b"", []]])
    lines = transactions.trace_eip3155("pectra", 1, tx, plain, ENV)
    assert len(lines) == 1
    assert json.loads(lines[0])["gasUsed"] == hex(21_000)


def _steps(code: str, fork: str = "pectra", gas_limit: int = 100_000) -> list[dict[str, JsonValue]]:
    """The steps of the transfer to OTHER with code `code` in hex, at `fork` and `gas_limit`."""
    state = rlp.encode(
        [[address(KEY), b"", _int(10**18), b"", []], [OTHER, b"", b"", bytes.fromhex(code), []]]
    )
    lines = transactions.trace_eip3155(fork, 1, _fee_market(1, gas_limit), state, ENV)
    return [as_object(parse(line)) for line in lines[:-1]]


def _gas(step: dict[str, JsonValue]) -> int:
    return int(as_str(step, "gas"), 16)


def test_undefined_byte() -> None:
    """A byte that is no opcode is named by its value, halts, and costs 0."""
    (step,) = _steps("0c")
    assert (step["opName"], step["error"], step["gasCost"]) == (
        "opcode 0xc not defined",
        "invalid opcode",
        "0x0",
    )


def test_designated_invalid() -> None:
    """The byte 0xfe is named INVALID, as EIP-141 names it, and halts at a cost of 0."""
    (step,) = _steps("fe")
    assert (step["opName"], step["error"], step["gasCost"]) == ("INVALID", "invalid opcode", "0x0")


def test_call_without_message() -> None:
    """A CALL of 2 wei from an account of 1 wei starts no message, but counts the gas it passes."""
    # CALL of the account itself, with 0x1000 gas and 2 wei, and empty input and output.
    *_, call, stop = _steps("60006000600060006002306110" + "00f1")
    # The price is 100 for a warm account and 9000 for a value, then the 4096 gas it passes.
    assert (call["opName"], call["gasCost"]) == ("CALL", hex(100 + 9000 + 4096))
    # The frame gets back the 4096 gas and the stipend of 2300, which it never paid.
    assert _gas(stop) == _gas(call) - 9100 + 2300
    assert stop["stack"] == ["0x0"]


def test_create_leaves_out_its_gas() -> None:
    """A CREATE counts its price, without the gas that it passes on to its initcode."""
    *_, create, stop = _steps("600060006000f0")
    assert (create["opName"], create["gasCost"]) == ("CREATE", hex(32_000))
    # The empty initcode returns all the gas it got, so the frame lost only the price.
    assert _gas(stop) == _gas(create) - 32_000


# SSTORE of 1 at slot 0, then SSTORE of 0 at slot 0, so the slot is new and then cleared again.
SET_THEN_CLEAR = "6001600055" + "6000600055"

# The state gas of a new slot by EIP-8037: 64 bytes at 1530 gas a byte.
STORAGE_SET_STATE_GAS = 64 * 1530

# The gas limit of a transaction from Fusaka, by EIP-7825.
TX_GAS_CAP = 2**24


def test_glamsterdam_sstore_spill() -> None:
    """At Glamsterdam, an SSTORE whose state gas spills counts only its execution gas.

    A transaction within the gas cap has no reservoir, so the state gas of the new slot spills.
    """
    _, _, fill, push, *_ = _steps(SET_THEN_CLEAR, "glamsterdam", 1_000_000)
    # The cold write of a new slot pays 2100 for the access and 10000 by EIP-8038.
    assert (fill["opName"], fill["gasCost"]) == ("SSTORE", hex(2_100 + 10_000))
    assert _gas(push) == _gas(fill) - 12_100 - STORAGE_SET_STATE_GAS


def test_glamsterdam_sstore_refill() -> None:
    """At Glamsterdam, an SSTORE that refills state gas into the gas left counts its price.

    The write that clears the new slot gets back the state gas that spilled when it was set.
    """
    *_, clear, stop = _steps(SET_THEN_CLEAR, "glamsterdam", 1_000_000)
    # The clearing write pays a warm access of 100, then the gas left rises by the refill.
    assert (clear["opName"], clear["gasCost"]) == ("SSTORE", hex(100))
    assert _gas(stop) == _gas(clear) - 100 + STORAGE_SET_STATE_GAS


def test_glamsterdam_sstore_from_reservoir() -> None:
    """At Glamsterdam, the reservoir pays the state gas, so the gas left falls by each cost."""
    _, _, fill, push, _, clear, stop = _steps(SET_THEN_CLEAR, "glamsterdam", TX_GAS_CAP + 10**6)
    assert (fill["gasCost"], clear["gasCost"]) == (hex(2_100 + 10_000), hex(100))
    assert _gas(push) == _gas(fill) - 12_100
    assert _gas(stop) == _gas(clear) - 100


def test_glamsterdam_selfdestruct_spill() -> None:
    """At Glamsterdam, a SELFDESTRUCT that creates an account counts only its execution gas.

    The frame holds the 1 wei of the transfer, so the beneficiary with no account gets one.
    """
    _, selfdestruct = _steps("73" + "33" * 20 + "ff", "glamsterdam", 1_000_000)
    # The base of 5000, a cold access of 3000, and the write of an account, 9000 by EIP-8038.
    assert (selfdestruct["opName"], selfdestruct["gasCost"]) == (
        "SELFDESTRUCT",
        hex(5_000 + 3_000 + 9_000),
    )


# The state gas of a new account by EIP-8037: 120 bytes at 1530 gas a byte.
NEW_ACCOUNT_STATE_GAS = 120 * 1530


def test_glamsterdam_call_new_account_spill() -> None:
    """At Glamsterdam, a CALL that sends value to a new account counts only its execution gas."""
    # CALL of an address with no account, with 0 gas and 1 wei, and empty input and output.
    code = "6000" * 4 + "6001" + "73" + "44" * 20 + "6000" + "f1"
    *_, call, stop = _steps(code, "glamsterdam", 1_000_000)
    # A cold access of 3000, and 11300 for the value: the write of an account and the stipend.
    assert (call["opName"], call["gasCost"]) == ("CALL", hex(3_000 + 11_300))
    # The callee gives back the stipend, and the state gas of the new account spills.
    assert _gas(stop) == _gas(call) - 14_300 + 2_300 - NEW_ACCOUNT_STATE_GAS


def test_glamsterdam_create_spill() -> None:
    """At Glamsterdam, a CREATE of a new account counts only its execution gas."""
    *_, create, stop = _steps("600060006000f0", "glamsterdam", 1_000_000)
    # The access and the write of the new account, by EIP-8038.
    assert (create["opName"], create["gasCost"]) == ("CREATE", hex(12_000))
    # The empty initcode returns its gas, and the state gas of the new account spills.
    assert _gas(stop) == _gas(create) - 12_000 - NEW_ACCOUNT_STATE_GAS


_CREATE = (evm.create_address(OTHER, 0), 1, b"")
_CREATE2 = (evm.create2_address(OTHER, bytes(32), b"\x00"), 0, b"\x00")


@pytest.mark.parametrize(
    ("fork", "op", "code", "gas_limit", "price", "destination"),
    [
        # London example from https://github.com/ethereum/EthLib/issues/5340.
        # Three PUSH1s leave 100,000 gas for CREATE with empty initcode.
        pytest.param(
            "london", "CREATE", "600060006000f000", 121_009, 32_000, _CREATE, id="london-create"
        ),
        # Four PUSH1s leave 100,000 gas for CREATE2 with one byte of zero-filled memory.
        # One word of memory expansion costs 3 gas and, by EIP-1014, hashing it costs 6.
        pytest.param(
            "london",
            "CREATE2",
            "6000600160006000f500",
            121_012,
            32_000 + 3 + 6,
            _CREATE2,
            id="london-create2",
        ),
        # Empty initcode costs nothing under EIP-3860.
        pytest.param(
            "pectra", "CREATE", "600060006000f000", 121_009, 32_000, _CREATE, id="pectra-create"
        ),
        # EIP-3860 adds 2 gas for the one word of initcode, which stays in the reported cost.
        pytest.param(
            "pectra",
            "CREATE2",
            "6000600160006000f500",
            121_012,
            32_000 + 3 + 6 + 2,
            _CREATE2,
            id="pectra-create2",
        ),
    ],
)
def test_create_collision_leaves_out_its_gas(
    fork: str,
    op: str,
    code: str,
    gas_limit: int,
    price: int,
    destination: tuple[bytes, int, bytes],
) -> None:
    """A collision reports the creation price and burns the gas forwarded to initcode."""
    target, nonce, target_code = destination
    creator_code = bytes.fromhex(code)
    state = rlp.encode(
        [
            [address(KEY), b"", _int(10**18), b"", []],
            [OTHER, b"", b"", creator_code, []],
            [target, _int(nonce), b"", target_code, []],
        ]
    )
    tx = _fee_market(1, gas_limit)
    lines = transactions.trace_eip3155(fork, 1, tx, state, ENV)
    *pushes, create, stop, summary = [as_object(parse(line)) for line in lines]
    assert (_gas(create), create["opName"], create["gasCost"]) == (100_000, op, hex(price))
    assert "error" not in create
    assert all(step["depth"] == 1 for step in [*pushes, create, stop])
    # EIP-150 leaves one 64th of the gas after the opcode price in the caller.
    gas_left = (100_000 - price) // 64
    assert (_gas(stop), stop["opName"], stop["stack"], stop["returnData"]) == (
        gas_left,
        "STOP",
        ["0x0"],
        "0x",
    )
    assert summary["pass"] is True
    assert summary["gasUsed"] == hex(gas_limit - gas_left)
    run = transactions.run(fork, 1, tx, state, ENV)
    assert (run.gas_used, run.succeeded) == (gas_limit - gas_left, True)
    accounts = {account[0]: account for account in run.accounts}
    assert accounts[OTHER] == (OTHER, 1, 1, creator_code, [])
    assert accounts[target] == (target, nonce, 0, target_code, [])
    assert summary["stateRoot"] == "0x" + run.state_root.hex()


# A second key, whose account the set-code transaction below authorizes.
AUTHORITY_KEY = bytes(31) + b"\x02"
DELEGATE = b"\x22" * 20


def _set_code_to_other(gas: int = 100_000, delegate: bytes = DELEGATE) -> bytes:
    """A set-code call of OTHER from the key, whose one authorization the second key signs."""
    tuple_fields: list[rlp.Item] = [_int(1), delegate, b""]
    signature = sign(AUTHORITY_KEY, keccak256(b"\x05" + rlp.encode(tuple_fields)))
    r, s, v = signature[:32], signature[32:64], signature[64]
    authorization = [*tuple_fields, _int(v), r.lstrip(b"\0"), s.lstrip(b"\0")]
    fields = [_int(1), b"", _int(1), _int(10), _int(gas), OTHER, b"", b"", [], [authorization]]
    signature = sign(KEY, keccak256(b"\x04" + rlp.encode(fields)))
    r, s, v = signature[:32], signature[32:64], signature[64]
    return b"\x04" + rlp.encode(fields + [_int(v), r.lstrip(b"\0"), s.lstrip(b"\0")])


def test_refund_holds_the_authorization_refund() -> None:
    """Each step reports the refund of EIP-7702 for an authority that exists, from the first one."""
    authority = [address(AUTHORITY_KEY), b"", _int(1), b"", []]
    state = rlp.encode([*rlp.decode(STATE), authority])
    lines = transactions.trace_eip3155("pectra", 1, _set_code_to_other(), state, ENV)
    steps = [as_object(parse(line)) for line in lines[:-1]]
    # PUSH1 then STOP; the authority exists, so the counter of the transaction holds 12500.
    assert [step["refund"] for step in steps] == [12_500, 12_500]


def test_refund_without_authority_account() -> None:
    """An authority with no account gives no refund, so each step reports 0."""
    lines = transactions.trace_eip3155("pectra", 1, _set_code_to_other(), STATE, ENV)
    steps = [as_object(parse(line)) for line in lines[:-1]]
    assert [step["refund"] for step in steps] == [0, 0]
