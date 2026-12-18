"""The EIP-8151 price and code check of ECRECOVER, with the vouches of EIP-8565."""

# EIP-8151 defines the price and account code check.
# Repository: ethereum/EIPs
# Commit: aa898f9d7fb96663cb153d90f97319749a0bffa0
# EIP-8565 supersedes the transient slot of EIP-8151.
# Repository: ethereum/EIPs
# Commit: b178fd67360d5bb959d84e14b53813dd93d3db71

from collections.abc import Sequence
from typing import Final, NamedTuple

import pytest

from ethlib.cryptography.keccak import keccak256
from ethlib.cryptography.secp256k1 import address, sign
from ethlib.execution import transactions
from ethlib.precompiles import PrecompileError, price, run as run_precompile
from ethlib.serialization import rlp
from ethlib.serialization.rlp import Item
from frame_transactions import ATOMIC_BATCH_FLAG, Mode, frame, int_bytes
from json_values import as_object, parse
from raising import raises

from .hegota import (
    _ENV,
    DELEGATE,
    DISABLED,
    ENABLED,
    FORK,
    Account,
    account_of,
    call,
    frame_receipts,
    frame_tx,
    run,
    state,
)
from .test_amsterdam import CHAIN_ID, KEY, _fee_market

# EIP-8151 used a prefix in transient storage. EIP-8565 ignores the old slot.
VOUCH_PREFIX: Final = bytes.fromhex(
    "0a49df071b52ad385cf3b868cfb9a22dcb15cf05316eb181a1c94a3b7ef68e19"
)

# EIP-8151, Gas Cost: 2800 before recovery, then the code check of a cold or a warm address.
BASE_GAS: Final = 2_800
COLD_TOTAL: Final = 5_900
WARM_TOTAL: Final = 3_000

# The order of the secp256k1 group, which a malleated signature subtracts `s` from.
SECP256K1N: Final = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

# The signer, whose code each case sets.
# The program account runs the calls when the signer does not.
SIGNER_KEY: Final = bytes(31) + b"\x03"
SIGNER: Final = address(SIGNER_KEY)
PROGRAM: Final = b"\xcc" * 20

# The forwarded gas of a call whose cost does not matter to the case.
AMPLE: Final = 10_000


def _input(message: bytes) -> bytes:
    """The input `hash || v || r || s` of ECRECOVER for the signer's signature of the message."""
    digest = keccak256(message)
    signature = sign(SIGNER_KEY, digest)
    return digest + (27 + signature[64]).to_bytes(32, "big") + signature[:64]


def _malleated(data: bytes) -> bytes:
    """The other signature of the same hash that recovers the same signer: `v` flipped, `n - s`."""
    v = int.from_bytes(data[32:64], "big")
    s = int.from_bytes(data[96:128], "big")
    flipped = (55 - v).to_bytes(32, "big")
    return data[:32] + flipped + data[64:96] + (SECP256K1N - s).to_bytes(32, "big")


def _vouch_slot(data: bytes) -> bytes:
    """EIP-8565 hashes the four 32-byte words used in recovery."""
    return keccak256(data[:128].ljust(128, b"\0"))


def _write(slot: bytes, value: int, opcode: str = "a5") -> bytes:
    """Push the value, push the key, then execute VOUCH or TSTORE."""
    return bytes.fromhex(f"60{value:02x} 7f{slot.hex()} {opcode}")


class Recovery(NamedTuple):
    """What one call of ECRECOVER gave: its success, the size of its output, and the output."""

    success: int
    size: int
    output: int


# The output of a recovery that gives the signer's address, left-padded to 32 bytes.
SIGNER_RECOVERED: Final = Recovery(1, 32, int.from_bytes(SIGNER, "big"))
EMPTY: Final = Recovery(1, 0, 0)
OUT_OF_GAS: Final = Recovery(0, 0, 0)


def _program(calls: Sequence[tuple[bytes, int]], vouch: tuple[bytes, int] | None) -> bytes:
    """Code that may vouch, then calls ECRECOVER on each input with the given gas.

    VOUCH writes a key and value before any calls.
    Call `j` stores its success at slot 3j, its output size at 3j + 1 and its output at 3j + 2.
    """
    code = ""
    if vouch is not None:
        slot, value = vouch
        code += _write(slot, value).hex()
    for j, (data, gas) in enumerate(calls):
        # Each word of the input: PUSH32 the word, PUSH1 its offset, MSTORE.
        assert len(data) <= 160
        for offset in range(0, len(data), 32):
            chunk = data[offset : offset + 32].ljust(32, b"\0")
            code += f" 7f{chunk.hex()} 60{offset:02x} 52"
        # Output size 32 and offset 160, input size and offset 0, the address 1.
        code += f" 6020 60a0 60{len(data):02x} 6000 6001"
        # PUSH3 the gas, STATICCALL, then PUSH1 3j, SSTORE.
        code += f" 62{gas:06x} fa 60{3 * j:02x} 55"
        # RETURNDATASIZE, PUSH1 3j + 1, SSTORE.
        code += f" 3d 60{3 * j + 1:02x} 55"
        # Read the result at offset 160 into slot 3j + 2, then clear the result in memory.
        code += f" 60a0 51 60{3 * j + 2:02x} 55 6000 60a0 52"
    return bytes.fromhex(code + " 00")


def _read(at: bytes, count: int, pre: bytes) -> list[Recovery]:
    """Call the account `at` on the pre-state, and read what each of its `count` recoveries gave."""
    result = run(call(at, gas=3_000_000), pre)
    assert result.succeeded is True
    return _results(result, at, count)


def _results(result: transactions.Run, at: bytes, count: int) -> list[Recovery]:
    """Read the three slots the program wrote for each recovery."""
    storage = account_of(result, at).storage
    return [
        Recovery(storage.get(3 * j, 0), storage.get(3 * j + 1, 0), storage.get(3 * j + 2, 0))
        for j in range(count)
    ]


def _recoveries(
    at: bytes,
    calls: Sequence[tuple[bytes, int]],
    *,
    vouch: tuple[bytes, int] | None = None,
    others: Sequence[Account] = (),
) -> list[Recovery]:
    """Run the program at `at`, beside the other accounts, and read each recovery."""
    pre = state(Account(at, _program(calls, vouch)), *others)
    return _read(at, len(calls), pre)


# EIP-8151, Account Code Check: empty code, an absent account, or exactly an EIP-7702 indicator.
@pytest.mark.parametrize(
    "signer",
    [
        [],
        [Account(SIGNER, balance=1)],
        [Account(SIGNER, ENABLED + DELEGATE)],
    ],
    ids=["absent", "no-code", "enabled-delegation"],
)
def test_permitted_code_gives_the_address(signer: list[Account]) -> None:
    recoveries = _recoveries(PROGRAM, [(_input(b"one"), AMPLE)], others=signer)
    assert recoveries == [SIGNER_RECOVERED]


# EIP-8151, Account Code Check: any other code is rejected.
# EIP-8151, Modified ecRecover Behavior, step 8: the output is then empty, with success.
@pytest.mark.parametrize(
    "signer_code",
    [
        b"\x00",
        DISABLED + DELEGATE,
        ENABLED + DELEGATE + b"\x00",
        ENABLED + DELEGATE[:19],
    ],
    ids=["contract", "disabled-delegation", "24-bytes", "22-bytes"],
)
def test_rejected_code_gives_empty_output(signer_code: bytes) -> None:
    others = [Account(SIGNER, signer_code)]
    assert _recoveries(PROGRAM, [(_input(b"one"), AMPLE)], others=others) == [EMPTY]


def test_vouch_gives_the_address() -> None:
    # EIP-8565 accepts any nonzero word that the signer wrote with VOUCH.
    data = _input(b"one")
    recoveries = _recoveries(SIGNER, [(data, AMPLE)], vouch=(_vouch_slot(data), 1))
    assert recoveries == [SIGNER_RECOVERED]


def test_disabled_account_vouches_through_its_delegate() -> None:
    # EIP-8565, ecRecover: an ECDSA-disabled account vouches from its delegate's code.
    # That code runs as the account, so VOUCH writes the account's vouch storage.
    data = _input(b"one")
    program = _program([(data, AMPLE)], (_vouch_slot(data), 1))
    pre = state(Account(SIGNER, DISABLED + DELEGATE), Account(DELEGATE, program))
    assert _read(SIGNER, 1, pre) == [SIGNER_RECOVERED]


# EIP-8565, ecRecover: a vouch holds for one input, with a non-zero value.
@pytest.mark.parametrize(
    "vouch",
    [
        (_vouch_slot(_input(b"two")), 1),
        (keccak256(VOUCH_PREFIX + _input(b"one")), 1),
        (_vouch_slot(_input(b"one")), 0),
    ],
    ids=["other-signature", "old-prefix", "zero-value"],
)
def test_vouch_for_another_input_gives_empty_output(vouch: tuple[bytes, int]) -> None:
    assert _recoveries(SIGNER, [(_input(b"one"), AMPLE)], vouch=vouch) == [EMPTY]


def test_vouch_does_not_cover_the_malleated_signature() -> None:
    # EIP-8565, ecRecover: the slot covers all four words of the input.
    # A vouch holds for one signature, not for every signature over the same hash.
    data = _input(b"one")
    calls = [(_malleated(data), AMPLE), (data, AMPLE)]
    recoveries = _recoveries(SIGNER, calls, vouch=(_vouch_slot(data), 1))
    assert recoveries == [EMPTY, SIGNER_RECOVERED]


def test_vouch_in_another_account_gives_empty_output() -> None:
    # EIP-8565, ecRecover: only the recovered account can vouch for the signature.
    data = _input(b"one")
    vouch = (_vouch_slot(data), 1)
    others = [Account(SIGNER, b"\x00")]
    assert _recoveries(PROGRAM, [(data, AMPLE)], vouch=vouch, others=others) == [EMPTY]


@pytest.mark.parametrize("prefixed", [False, True])
def test_tstore_cannot_vouch(prefixed: bool) -> None:
    # Neither the old prefixed slot nor the current key grants TSTORE this authority.
    data = _input(b"one")
    key = keccak256(VOUCH_PREFIX + data) if prefixed else _vouch_slot(data)
    code = _write(key, 1, "5d") + _program([(data, AMPLE)], None)
    assert _read(SIGNER, 1, state(Account(SIGNER, code))) == [EMPTY]


def test_vouch_and_transient_storage_are_independent() -> None:
    data = _input(b"one")
    key = _vouch_slot(data)
    # TLOAD returns the original transient word after VOUCH writes the same key.
    load = bytes.fromhex(f"7f{key.hex()} 5c 6003 55")
    code = _write(key, 7, "5d") + _write(key, 2) + load + _write(key, 0, "5d")
    code += _program([(data, AMPLE)], None)
    result = run(call(SIGNER, gas=3_000_000), state(Account(SIGNER, code)))
    assert result.succeeded is True
    assert account_of(result, SIGNER).storage[3] == 7
    assert _results(result, SIGNER, 1) == [SIGNER_RECOVERED]


def test_zero_clears_a_vouch() -> None:
    data = _input(b"one")
    key = _vouch_slot(data)
    code = _write(key, 1) + _program([(data, AMPLE)], (key, 0))
    assert _read(SIGNER, 1, state(Account(SIGNER, code))) == [EMPTY]


def test_vouch_uses_only_the_four_recovery_words() -> None:
    # This signature ends in a zero byte, so the 127-byte input recovers the same signer.
    data = _input(b"15")
    assert data[-1] == 0
    calls = [(data[:-1], AMPLE), (data + b"ignored", AMPLE), (data, AMPLE)]
    assert _recoveries(SIGNER, calls, vouch=(keccak256(data), 255)) == [SIGNER_RECOVERED] * 3


def test_vouch_cannot_replace_recovery() -> None:
    # A zero r makes recovery fail even if the account sets a vouch for the exact bytes.
    data = _input(b"one")
    invalid = data[:64] + bytes(32) + data[96:]
    assert _recoveries(SIGNER, [(invalid, BASE_GAS)], vouch=(_vouch_slot(invalid), 1)) == [EMPTY]


@pytest.mark.parametrize("value", [0, 1])
def test_vouch_fork_and_gas(value: int) -> None:
    # EIP-8565 charges 100 gas, including a zero write. The two PUSHes are common.
    code = _write(bytes(32), value)
    pre = state(Account(PROGRAM, code))
    tx = call(PROGRAM, gas=100_000)
    before = transactions.run("glamsterdam", CHAIN_ID, tx, pre, _ENV)
    assert before.succeeded is False
    base = run(tx, state(Account(PROGRAM, code[:-1] + b"\x00")))
    paid = run(tx, pre)
    assert base.succeeded is True
    assert paid.succeeded is True
    assert paid.gas_used == base.gas_used + 100
    assert run(call(PROGRAM, gas=paid.gas_used), pre).succeeded is True
    short = run(call(PROGRAM, gas=paid.gas_used - 1), pre)
    assert short.succeeded is False
    assert short.gas_used == paid.gas_used - 1


def test_vouch_trace() -> None:
    pre = state(Account(PROGRAM, _write(bytes(32), 1)))
    tx = call(PROGRAM, gas=100_000)
    # The first two steps push the value and key. The third bytecode instruction is 0xa5.
    old = transactions.trace_eip3155("glamsterdam", CHAIN_ID, tx, pre, _ENV)
    assert as_object(parse(old[2]))["error"] == "invalid opcode"
    lines = transactions.trace_eip3155(FORK, CHAIN_ID, tx, pre, _ENV)
    step = as_object(parse(lines[2]))
    assert (step["op"], step["opName"], step["gasCost"]) == (0xA5, "VOUCH", "0x64")
    assert step["stack"] == ["0x1", "0x0"]
    stop = as_object(parse(lines[3]))
    assert (stop["pc"], stop["stack"], stop["refund"]) == (36, [], 0)


@pytest.mark.parametrize("push", ["", "6001"])
def test_vouch_underflow(push: str) -> None:
    pre = state(Account(PROGRAM, bytes.fromhex(push + "a5")))
    result = run(call(PROGRAM, gas=100_000), pre)
    assert result.succeeded is False
    assert result.gas_used == 100_000


@pytest.mark.parametrize(
    "opcode, end, success, expected",
    [
        ("fa", "00", 0, EMPTY),
        ("f1", "00", 1, EMPTY),
        ("f2", "00", 1, SIGNER_RECOVERED),
        ("f4", "00", 1, SIGNER_RECOVERED),
        ("f4", "5f5ffd", 0, EMPTY),
        ("f4", "fe", 0, EMPTY),
    ],
    ids=["static", "call", "callcode", "delegatecall", "revert", "invalid"],
)
def test_vouch_in_child_call(opcode: str, end: str, success: int, expected: Recovery) -> None:
    # Only CALLCODE and DELEGATECALL execute in the signer's storage context.
    data = _input(b"one")
    library = _write(_vouch_slot(data), 1) + bytes.fromhex(end)
    # No input or output, and zero value for CALL and CALLCODE.
    value = "5f" if opcode in {"f1", "f2"} else ""
    forward = bytes.fromhex(f"5f5f5f5f {value} 73{DELEGATE.hex()} 62010000 {opcode} 6003 55")
    code = forward + _program([(data, AMPLE)], None)
    pre = state(Account(SIGNER, code), Account(DELEGATE, library))
    result = run(call(SIGNER, gas=3_000_000), pre)
    assert result.succeeded is True
    assert account_of(result, SIGNER).storage.get(3, 0) == success
    assert _results(result, SIGNER, 1) == [expected]


@pytest.mark.parametrize(
    "end, batch, expected",
    [
        ("00", False, SIGNER_RECOVERED),
        ("5f5ffd", False, EMPTY),
        ("fe", False, EMPTY),
        ("00", True, EMPTY),
    ],
    ids=["success", "revert", "invalid", "unrolled"],
)
def test_vouch_across_frames(end: str, batch: bool, expected: Recovery) -> None:
    # A signer vouches in one frame. A different account checks the signature in a later frame.
    data = _input(b"one")
    signer = _write(_vouch_slot(data), 1) + bytes.fromhex(end)
    pre = state(Account(SIGNER, signer), Account(PROGRAM, _program([(data, AMPLE)], None)))
    flags = ATOMIC_BATCH_FLAG if batch else 0
    frames = [frame(Mode.SENDER, execution=100_000, target=SIGNER, flags=flags)]
    statuses = [1, 1, int(end == "00")]
    if batch:
        # The closing frame fails its entry charge and rolls back the earlier vouch.
        frames.append(frame(Mode.SENDER, execution=1))
        statuses.append(0)
    frames.append(frame(Mode.SENDER, execution=100_000, state=1_000_000, target=PROGRAM))
    result = run(frame_tx(frames), pre)
    assert [receipt.status for receipt in frame_receipts(result)] == [*statuses, 1]
    assert _results(result, PROGRAM, 1) == [expected]


def test_unrolled_clear_restores_the_earlier_vouch() -> None:
    data = _input(b"one")
    # Take the vouch value from CALLDATALOAD, and use the same key in both writes.
    signer = bytes.fromhex(f"5f 35 7f{_vouch_slot(data).hex()} a5")
    pre = state(Account(SIGNER, signer), Account(PROGRAM, _program([(data, AMPLE)], None)))
    frames = [
        frame(Mode.SENDER, execution=100_000, target=SIGNER, data=b"\x01"),
        frame(Mode.SENDER, execution=100_000, target=SIGNER, flags=ATOMIC_BATCH_FLAG),
        frame(Mode.SENDER, execution=1),
        frame(Mode.SENDER, execution=100_000, state=1_000_000, target=PROGRAM),
    ]
    result = run(frame_tx(frames), pre)
    assert [receipt.status for receipt in frame_receipts(result)] == [1, 1, 1, 1, 0, 1]
    assert _results(result, PROGRAM, 1) == [SIGNER_RECOVERED]


def test_vouch_expires_at_transaction_end() -> None:
    data = _input(b"one")
    signer = _write(_vouch_slot(data), 1)
    pre = state(Account(SIGNER, signer), Account(PROGRAM, _program([(data, AMPLE)], None)))
    first = run(call(SIGNER, gas=100_000), pre)
    assert first.succeeded is True
    # Carry every account and storage write into the second transaction.
    accounts: list[Item] = [
        [at, int_bytes(nonce), int_bytes(balance), code, [[k, int_bytes(v)] for k, v in slots]]
        for at, nonce, balance, code, slots in first.accounts
    ]
    assert account_of(first, SIGNER).storage == {}
    second = run(_fee_market(PROGRAM, gas=3_000_000, nonce=1), rlp.encode(accounts))
    assert second.succeeded is True
    assert _results(second, PROGRAM, 1) == [EMPTY]


def test_cold_then_warm_signer() -> None:
    # EIP-8151, Gas Cost: 5900 for a cold signer, then 3000 once the paid check warmed it.
    data = _input(b"one")
    gases = [COLD_TOTAL - 1, COLD_TOTAL, WARM_TOTAL - 1, WARM_TOTAL]
    recoveries = _recoveries(PROGRAM, [(data, gas) for gas in gases])
    assert recoveries == [OUT_OF_GAS, SIGNER_RECOVERED, OUT_OF_GAS, SIGNER_RECOVERED]


@pytest.mark.parametrize("vouched", [False, True])
def test_rejected_check_still_costs_the_fee(vouched: bool) -> None:
    # EIP-8151, Gas Cost: the running signer is warm, and its check costs 200 whatever it finds.
    data = _input(b"one")
    vouch = (_vouch_slot(data), 1) if vouched else None
    calls = [(data, WARM_TOTAL - 1), (data, WARM_TOTAL)]
    last = SIGNER_RECOVERED if vouched else EMPTY
    assert _recoveries(SIGNER, calls, vouch=vouch) == [OUT_OF_GAS, last]


# EIP-8151, Modified ecRecover Behavior, step 2: a failed recovery, or an input rejected before it.
# A `v` of 29 is neither 27 nor 28, and `r = 0` and `s = n` are out of range.
# No point of the curve has the x-coordinate 5, since `5^3 + 7` is not a square modulo p.
@pytest.mark.parametrize(
    "word, value",
    [(1, 29), (2, 0), (3, SECP256K1N), (2, 5)],
    ids=["v", "r", "s", "no-point"],
)
def test_failed_recovery_costs_the_base_alone(word: int, value: int) -> None:
    # EIP-8151, Gas Cost: when recovery fails, no fee is added to the base 2800 gas.
    data = _input(b"one")
    data = data[: 32 * word] + value.to_bytes(32, "big") + data[32 * word + 32 :]
    recoveries = _recoveries(PROGRAM, [(data, BASE_GAS - 1), (data, BASE_GAS)])
    assert recoveries == [OUT_OF_GAS, EMPTY]


def test_price() -> None:
    # EIP-8151, Gas Cost: the base of the precompile is 2800 at Hegotá, and 3000 before.
    assert price(FORK, 0x01, b"") == BASE_GAS
    assert price("glamsterdam", 0x01, b"") == 3_000
    # EIP-8151, Modified ecRecover Behavior, step 1: below the base, the call halts.
    message = (
        "EthLib.Execution.Evm.Precompiles.PrecompileError.ecrecover "
        "(EthLib.Execution.Evm.Precompiles.Ecrecover.EcrecoverError.outOfGas "
        "(cost := 2800) (gas := 2799))"
    )
    with raises(PrecompileError, message):
        run_precompile(FORK, 0x01, _input(b"one"), BASE_GAS - 1)


def _set_code(count: int) -> bytes:
    """A signed type 4 call to the program with `count` authorizations, none recovered here."""
    fields: list[Item] = [b"\x01", b"", b"\x01", b"\x0a", int_bytes(100_000), PROGRAM, b"", b"", []]
    authorization: list[Item] = [b"", DELEGATE, b"", b"", b"\x01", b"\x01"]
    fields.append([authorization] * count)
    signature = sign(KEY, keccak256(b"\x04" + rlp.encode(fields)))
    r, s, v = signature[:32], signature[32:64], signature[64]
    return b"\x04" + rlp.encode([*fields, int_bytes(v), r.lstrip(b"\0"), s.lstrip(b"\0")])


def test_authorization_price_is_unchanged() -> None:
    # EIP-8151, Account Access Gas: only the charge of the precompile changes.
    # The recovery that EIP-8037 prices into each authorization stays at 3000.
    one, two = _set_code(1), _set_code(2)
    for tx in (one, two):
        assert transactions.intrinsic_gas(FORK, tx) == transactions.intrinsic_gas("glamsterdam", tx)
    # Each authorization costs `EXECUTION_PER_AUTH_BASE_COST` of EIP-8037, the sum of four parts.
    # They are 101 bytes at 16 gas, the recovery at 3000, a cold access and two warm accesses.
    added = transactions.intrinsic_gas(FORK, two) - transactions.intrinsic_gas(FORK, one)
    assert added == 101 * 16 + 3_000 + 3_000 + 2 * 100
