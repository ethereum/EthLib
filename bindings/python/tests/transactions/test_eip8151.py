"""The price, the account code check and the vouched signatures of ECRECOVER under EIP-8151."""

# Every expected value comes from the text of EIP-8151 in this commit.
# Repository: ethereum/EIPs
# Commit: aa898f9d7fb96663cb153d90f97319749a0bffa0

from collections.abc import Sequence
from typing import Final, NamedTuple

import pytest

from ethlib.cryptography.keccak import keccak256
from ethlib.cryptography.secp256k1 import address, sign
from ethlib.execution import transactions
from ethlib.precompiles import PrecompileError, price, run as run_precompile
from ethlib.serialization import rlp
from ethlib.serialization.rlp import Item
from frame_transactions import int_bytes
from raising import raises

from .hegota import DELEGATE, DISABLED, ENABLED, FORK, Account, account_of, call, run, state
from .test_amsterdam import KEY

# EIP-8151, Vouched Signatures: the prefix of a vouch slot.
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
    """EIP-8151, Vouched Signatures: `keccak256(VOUCH_PREFIX + hash + v + r + s)`."""
    return keccak256(VOUCH_PREFIX + data)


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

    A vouch is a slot and a value, which TSTORE writes first.
    Call `j` stores its success at slot 3j, its output size at 3j + 1 and its output at 3j + 2.
    """
    code = ""
    if vouch is not None:
        slot, value = vouch
        # PUSH1 the value, PUSH32 the slot, TSTORE.
        code += f"60{value:02x} 7f" + slot.hex() + " 5d"
    for j, (data, gas) in enumerate(calls):
        # Each word of the input: PUSH32 the word, PUSH1 its offset, MSTORE.
        for i in range(4):
            code += " 7f" + data[32 * i : 32 * i + 32].hex() + f" 60{32 * i:02x} 52"
        # Output size 32 and offset 128, input size 128 and offset 0, the address 1.
        code += " 6020 6080 6080 6000 6001"
        # PUSH3 the gas, STATICCALL, then PUSH1 3j, SSTORE.
        code += f" 62{gas:06x} fa 60{3 * j:02x} 55"
        # RETURNDATASIZE, PUSH1 3j + 1, SSTORE.
        code += f" 3d 60{3 * j + 1:02x} 55"
        # PUSH1 128, MLOAD, PUSH1 3j + 2, SSTORE, then PUSH1 0, PUSH1 128, MSTORE clears it.
        code += f" 6080 51 60{3 * j + 2:02x} 55 6000 6080 52"
    return bytes.fromhex(code + " 00")


def _read(at: bytes, count: int, pre: bytes) -> list[Recovery]:
    """Call the account `at` on the pre-state, and read what each of its `count` recoveries gave."""
    result = run(call(at, gas=3_000_000), pre)
    assert result.succeeded is True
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


def test_vouch_prefix() -> None:
    # EIP-8151, Vouched Signatures: the prefix is the hash of its label, as the EIP states.
    assert keccak256(b"EIP-8151 vouch") == VOUCH_PREFIX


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
    # EIP-8151, Modified ecRecover Behavior, step 7: the signer runs code that vouches.
    data = _input(b"one")
    recoveries = _recoveries(SIGNER, [(data, AMPLE)], vouch=(_vouch_slot(data), 1))
    assert recoveries == [SIGNER_RECOVERED]


def test_disabled_account_vouches_through_its_delegate() -> None:
    # EIP-8151, Vouched Signatures: an ECDSA-disabled account vouches from its delegate's code.
    # That code runs as the account, so TSTORE writes the account's transient storage.
    data = _input(b"one")
    program = _program([(data, AMPLE)], (_vouch_slot(data), 1))
    pre = state(Account(SIGNER, DISABLED + DELEGATE), Account(DELEGATE, program))
    assert _read(SIGNER, 1, pre) == [SIGNER_RECOVERED]


# EIP-8151, Vouched Signatures: a vouch holds for one input, with a non-zero value.
@pytest.mark.parametrize(
    "vouch",
    [
        (_vouch_slot(_input(b"two")), 1),
        (keccak256(_input(b"one")), 1),
        (_vouch_slot(_input(b"one")), 0),
    ],
    ids=["other-signature", "no-prefix", "zero-value"],
)
def test_vouch_for_another_input_gives_empty_output(vouch: tuple[bytes, int]) -> None:
    assert _recoveries(SIGNER, [(_input(b"one"), AMPLE)], vouch=vouch) == [EMPTY]


def test_vouch_does_not_cover_the_malleated_signature() -> None:
    # EIP-8151, Vouched Signatures: the slot covers all four words of the input.
    # A vouch holds for one signature, not for every signature over the same hash.
    data = _input(b"one")
    calls = [(_malleated(data), AMPLE), (data, AMPLE)]
    recoveries = _recoveries(SIGNER, calls, vouch=(_vouch_slot(data), 1))
    assert recoveries == [EMPTY, SIGNER_RECOVERED]


def test_vouch_in_another_account_gives_empty_output() -> None:
    # EIP-8151, Vouched Signatures: the slot is read in the transient storage of the signer.
    data = _input(b"one")
    vouch = (_vouch_slot(data), 1)
    others = [Account(SIGNER, b"\x00")]
    assert _recoveries(PROGRAM, [(data, AMPLE)], vouch=vouch, others=others) == [EMPTY]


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
