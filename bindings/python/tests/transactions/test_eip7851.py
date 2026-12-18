"""The SETSELFDELEGATE instruction of EIP-7851 at Hegotá, against the EIP text."""

# Every expected value comes from the text of EIP-7851 in this commit.
# Repository: ethereum/EIPs
# Commit: 870c91f28b184b0d2202b796a16a3b32ec56d355

from typing import Final

import pytest

from ethlib.cryptography.keccak import keccak256
from ethlib.cryptography.secp256k1 import address, sign
from ethlib.execution import transactions
from ethlib.serialization import rlp
from ethlib.serialization.rlp import Item
from raising import raises

from .hegota import (
    CHAIN_ID,
    DELEGATE,
    DISABLED,
    ENABLED,
    SENDER,
    Account,
    account_of,
    call,
    int_bytes,
    run,
    signed,
    state,
    word,
)

# EIP-7851, Parameters.
SETSELFDELEGATE_ACCESS_GAS: Final = 100
SETSELFDELEGATE_WRITE_GAS: Final = 9_000

# EIP-8037: the cost per state byte, and the hash cost per word of deposited code.
CPSB: Final = 1_530
CODE_HASH_PER_WORD: Final = 6

# The authority, which holds a delegation indicator, another delegate, and three contracts.
AUTHORITY: Final = b"\xaa" * 20
NEW_DELEGATE: Final = b"\x33" * 20
CALLER: Final = b"\xcc" * 20
INNER: Final = b"\xbb" * 20
LIBRARY: Final = b"\xee" * 20

# The delegate's code names the delegate in the first word of its call data.
# PUSH1 0, CALLDATALOAD, SETSELFDELEGATE.
SET_FROM_CALLDATA: Final = bytes.fromhex("600035a7")

# The same code with STOP in place of SETSELFDELEGATE, which costs 0 gas.
STOP_AFTER_CALLDATA: Final = bytes.fromhex("60003500")

GAS_LIMIT: Final = 200_000


def _delegated(prefix: bytes, *others: Account, delegate_code: bytes = SET_FROM_CALLDATA) -> bytes:
    """The authority delegating to the delegate under this prefix, the delegate, then others."""
    authority = Account(AUTHORITY, prefix + DELEGATE)
    return state(authority, Account(DELEGATE, delegate_code), *others)


def _call_authority(named: bytes) -> bytes:
    """Code that calls the authority with the word of `named` as data, and leaves the result."""
    return bytes.fromhex(
        # PUSH32 the word, PUSH1 0, MSTORE.
        "7f" + word(named).hex() + "600052"
        # Return size 0 and offset 0, data size 32 and offset 0, value 0.
        "6000 6000 6020 6000 6000"
        # PUSH20 the authority, GAS, CALL.
        "73" + AUTHORITY.hex() + "5a f1"
    )


# EIP-7851, SETSELFDELEGATE: write gas is charged when the new indicator differs from the code.
# The cost is the gas of the call less that of the same call with STOP in its place.
# Both calls carry the same data and resolve the same delegation, so only the instruction differs.
@pytest.mark.parametrize(
    "prefix, named, cost",
    [
        # An ECDSA-enabled delegation to another delegate.
        (ENABLED, NEW_DELEGATE, SETSELFDELEGATE_ACCESS_GAS + SETSELFDELEGATE_WRITE_GAS),
        # The prefix alone differs, so naming the same delegate still writes.
        (ENABLED, DELEGATE, SETSELFDELEGATE_ACCESS_GAS + SETSELFDELEGATE_WRITE_GAS),
        # An ECDSA-disabled delegation redelegates and stays disabled.
        (DISABLED, NEW_DELEGATE, SETSELFDELEGATE_ACCESS_GAS + SETSELFDELEGATE_WRITE_GAS),
        # The new indicator equals the code, so only the access is charged.
        (DISABLED, DELEGATE, SETSELFDELEGATE_ACCESS_GAS),
    ],
)
def test_set_cost_and_indicator(prefix: bytes, named: bytes, cost: int) -> None:
    tx = call(AUTHORITY, gas=GAS_LIMIT, data=word(named))
    with_set = run(tx, _delegated(prefix))
    without = run(tx, _delegated(prefix, delegate_code=STOP_AFTER_CALLDATA))
    assert (with_set.succeeded, without.succeeded) == (True, True)
    assert with_set.gas_used - without.gas_used == cost
    # EIP-7851, SETSELFDELEGATE: the top-level frame ends, so the indicator is written.
    assert account_of(with_set, AUTHORITY).code == DISABLED + named


def test_set_reads_the_low_160_bits() -> None:
    # EIP-7851, SETSELFDELEGATE: the low 160 bits of the stack item are the delegate.
    tx = call(AUTHORITY, gas=GAS_LIMIT, data=b"\xff" * 12 + NEW_DELEGATE)
    result = run(tx, _delegated(ENABLED))
    assert result.succeeded is True
    assert account_of(result, AUTHORITY).code == DISABLED + NEW_DELEGATE


# EIP-7851, SETSELFDELEGATE: the cases that cause an exceptional halt.
# A halt of the top-level frame consumes the whole gas limit, and the code stays.
@pytest.mark.parametrize(
    "to, pre, named, code",
    [
        # The raw code of the account is a regular contract, not a delegation indicator.
        (
            DELEGATE,
            state(Account(DELEGATE, SET_FROM_CALLDATA)),
            NEW_DELEGATE,
            SET_FROM_CALLDATA,
        ),
        # The delegate address is zero.
        (AUTHORITY, _delegated(ENABLED), bytes(20), ENABLED + DELEGATE),
        (AUTHORITY, _delegated(DISABLED), bytes(20), DISABLED + DELEGATE),
    ],
    ids=["regular-code", "zero-from-enabled", "zero-from-disabled"],
)
def test_set_halts(to: bytes, pre: bytes, named: bytes, code: bytes) -> None:
    result = run(call(to, gas=GAS_LIMIT, data=word(named)), pre)
    assert result.succeeded is False
    assert result.gas_used == GAS_LIMIT
    assert account_of(result, to).code == code


# Creations pay for a new account in state gas, so they get more gas than calls.
CREATE_GAS_LIMIT: Final = 1_000_000

# A creation transaction of the sender, at nonce 0, creates this account.
CREATED: Final = keccak256(rlp.encode([SENDER, b""]))[12:]

# Init code that names the new delegate: PUSH20 the new delegate, SETSELFDELEGATE.
SET_IN_INIT: Final = bytes.fromhex("73" + NEW_DELEGATE.hex() + "a7")


def _create(init: bytes, *accounts: Account) -> transactions.Run:
    """A creation transaction of the sender with this init code, over these accounts."""
    return run(call(b"", gas=CREATE_GAS_LIMIT, data=init), state(*accounts))


def test_set_in_init_code_deposits_the_indicator() -> None:
    # EIP-7851, SETSELFDELEGATE: an account being created deposits the pending indicator.
    result = _create(SET_IN_INIT)
    assert result.succeeded is True
    assert account_of(result, CREATED).code == DISABLED + NEW_DELEGATE


def test_set_in_init_code_cost() -> None:
    # EIP-7851, SETSELFDELEGATE: in an account being created, the instruction costs the access.
    # EIP-7851, SETSELFDELEGATE: the deposit is that of 23 bytes of code under EIP-8037.
    # The other init code has JUMPDEST, which costs 1 gas, in place of SETSELFDELEGATE.
    # Both are one non-zero byte, so the transactions cost the same before execution.
    with_set = _create(SET_IN_INIT)
    without = _create(bytes.fromhex("73" + NEW_DELEGATE.hex() + "5b"))
    assert (with_set.succeeded, without.succeeded) == (True, True)
    assert account_of(without, CREATED).code == b""
    deposit = CODE_HASH_PER_WORD + 23 * CPSB
    assert with_set.gas_used - without.gas_used == SETSELFDELEGATE_ACCESS_GAS - 1 + deposit


@pytest.mark.parametrize("missing, succeeded", [(0, True), (1, False)], ids=["paid", "short"])
def test_set_in_init_code_without_gas_for_the_deposit(missing: int, succeeded: bool) -> None:
    # EIP-7851, SETSELFDELEGATE: the creation fails when the gas left cannot pay the deposit.
    # The other init code has JUMPDEST, which costs 1 gas, in place of SETSELFDELEGATE.
    without = _create(bytes.fromhex("73" + NEW_DELEGATE.hex() + "5b"))
    deposit = CODE_HASH_PER_WORD + 23 * CPSB
    limit = without.gas_used + SETSELFDELEGATE_ACCESS_GAS - 1 + deposit - missing
    result = run(call(b"", gas=limit, data=SET_IN_INIT), state())
    assert result.succeeded is succeeded
    # A failed creation leaves no account behind.
    created = [code for found, _, _, code, _ in result.accounts if found == CREATED]
    assert created == ([DISABLED + NEW_DELEGATE] if succeeded else [])


def _init_through(opcode: str, end: str) -> bytes:
    """Init code that sends the new delegate to the forwarder with this call opcode, then ends."""
    # CALLCODE and CALL take a value, of 0; DELEGATECALL takes none.
    value = "" if opcode == "f4" else "6000"
    # PUSH32 the word, PUSH1 0, MSTORE.
    store = "7f" + word(NEW_DELEGATE).hex() + "600052"
    # Return size 0 and offset 0, data size 32 and offset 0, then the value.
    arguments = "6000 6000 6020 6000" + value
    # PUSH20 the forwarder, GAS, the call, POP.
    send = "73" + INNER.hex() + "5a" + opcode + "50"
    return bytes.fromhex(store + arguments + send + end)


def _forwarder(end: str) -> Account:
    """A contract that runs the library on its call data with DELEGATECALL, then ends."""
    code = bytes.fromhex(
        # Size 32, offset 0, destination 0, then CALLDATACOPY.
        "6020 6000 6000 37"
        # Return size 0 and offset 0, data size 32 and offset 0.
        "6000 6000 6020 6000"
        # PUSH20 the library, GAS, DELEGATECALL, POP.
        "73" + LIBRARY.hex() + "5a f4 50" + end
    )
    return Account(INNER, code)


# EIP-7851, SETSELFDELEGATE: DELEGATECALL and CALLCODE from init code stay in the new account.
# So the instruction records an indicator in the frame that they enter.
# A frame entered with CALL runs for the callee, a regular contract, so the instruction halts.
# A frame that reverts discards the indicator recorded within it.
@pytest.mark.parametrize(
    "opcode, end, code",
    [
        ("f4", "00", DISABLED + NEW_DELEGATE),
        ("f2", "00", DISABLED + NEW_DELEGATE),
        ("f1", "00", b""),
        # PUSH1 0, PUSH1 0, REVERT.
        ("f4", "60006000fd", b""),
    ],
    ids=["delegatecall", "callcode", "call", "delegatecall-reverts"],
)
def test_set_in_a_frame_of_the_init_code(opcode: str, end: str, code: bytes) -> None:
    library = Account(LIBRARY, SET_FROM_CALLDATA)
    result = _create(_init_through(opcode, "00"), _forwarder(end), library)
    assert result.succeeded is True
    assert account_of(result, CREATED).code == code


def test_later_set_in_init_code_replaces_the_pending_indicator() -> None:
    # EIP-7851, SETSELFDELEGATE: several executions replace each other, so the last one counts.
    # The init code records the new delegate through DELEGATECALL, then names the old delegate.
    init = _init_through("f4", "73" + DELEGATE.hex() + "a7")
    result = _create(init, _forwarder("00"), Account(LIBRARY, SET_FROM_CALLDATA))
    assert result.succeeded is True
    assert account_of(result, CREATED).code == DISABLED + DELEGATE


def test_returned_data_with_a_pending_indicator_halts() -> None:
    # EIP-7851, SETSELFDELEGATE: init code that returns data while an indicator is pending fails.
    # PUSH1 1, PUSH1 0, RETURN: one byte of returned data.
    init = _init_through("f4", "6001 6000 f3")
    result = _create(init, _forwarder("00"), Account(LIBRARY, SET_FROM_CALLDATA))
    assert result.succeeded is False
    assert result.gas_used == CREATE_GAS_LIMIT


def test_deposited_indicator_is_visible_at_once() -> None:
    # EIP-7851, SETSELFDELEGATE: the deposited indicator is visible once the creation completes.
    factory = bytes.fromhex(
        # PUSH22 the init code, PUSH1 0, MSTORE: it fills bytes 10 to 31 of memory.
        "75" + SET_IN_INIT.hex() + "600052"
        # Size 22, offset 10, value 0, CREATE.
        "6016 600a 6000 f0"
        # DUP1, PUSH1 0, SSTORE: the address goes to slot 0.
        "80 6000 55"
        # EXTCODESIZE, PUSH1 1, SSTORE: the size of its code goes to slot 1.
        "3b 6001 55"
    )
    result = run(call(CALLER, gas=CREATE_GAS_LIMIT), state(Account(CALLER, factory)))
    assert result.succeeded is True
    storage = account_of(result, CALLER).storage
    created = storage[0].to_bytes(20, "big")
    assert storage[1] == 23
    assert account_of(result, created).code == DISABLED + NEW_DELEGATE


def test_static_context_halts() -> None:
    # EIP-7851, SETSELFDELEGATE: executed in a static context, it halts.
    code = bytes.fromhex(
        # PUSH32 the word, PUSH1 0, MSTORE.
        "7f" + word(NEW_DELEGATE).hex() + "600052"
        # Return size 0 and offset 0, data size 32 and offset 0.
        "6000 6000 6020 6000"
        # PUSH20 the authority, PUSH3 65536, STATICCALL.
        # A halt takes the gas it forwards, so the gas left pays for the store below.
        "73" + AUTHORITY.hex() + "62010000 fa"
        # ISZERO, PUSH1 0, SSTORE.
        "15 6000 55"
    )
    result = run(call(CALLER, gas=GAS_LIMIT), _delegated(ENABLED, Account(CALLER, code)))
    assert result.succeeded is True
    # The inner call failed, and the authority keeps its code.
    assert account_of(result, CALLER).storage == {0: 1}
    assert account_of(result, AUTHORITY).code == ENABLED + DELEGATE


# EIP-7851, SETSELFDELEGATE: the authority is the current execution-context address.
# The authority's delegate runs the code of a library with DELEGATECALL, in the authority's context.
# A regular contract that does the same is not a delegation indicator, so the library halts.
@pytest.mark.parametrize("delegated", [True, False])
def test_set_through_delegatecall(delegated: bool) -> None:
    forward = bytes.fromhex(
        # Size 32, offset 0, destination 0, then CALLDATACOPY.
        "6020 6000 6000 37"
        # Return size 0 and offset 0, data size 32 and offset 0.
        "6000 6000 6020 6000"
        # PUSH20 the library, GAS, DELEGATECALL, STOP.
        "73" + LIBRARY.hex() + "5a f4 00"
    )
    library = Account(LIBRARY, SET_FROM_CALLDATA)
    if delegated:
        to, pre = AUTHORITY, _delegated(ENABLED, library, delegate_code=forward)
    else:
        to, pre = CALLER, state(Account(CALLER, forward), library)
    result = run(call(to, gas=GAS_LIMIT, data=word(NEW_DELEGATE)), pre)
    assert result.succeeded is True
    expected = DISABLED + NEW_DELEGATE if delegated else forward
    assert account_of(result, to).code == expected


# EIP-7851, SETSELFDELEGATE: pending indicators follow normal EVM revert semantics.
# A frame that reverts or halts discards those recorded since it was entered.
@pytest.mark.parametrize(
    "end, written",
    [
        # STOP.
        ("00", True),
        # PUSH1 0, PUSH1 0, REVERT.
        ("60006000fd", False),
        # INVALID, an exceptional halt.
        ("fe", False),
    ],
    ids=["stop", "revert", "halt"],
)
def test_pending_indicator_follows_the_inner_frame(end: str, written: bool) -> None:
    # The inner contract calls the authority, then ends.
    inner = _call_authority(NEW_DELEGATE) + bytes.fromhex("50" + end)
    outer = bytes.fromhex(
        # Return size 0 and offset 0, data size 0 and offset 0, value 0.
        "6000 6000 6000 6000 6000"
        # PUSH20 the inner contract, PUSH3 65536, CALL.
        "73" + INNER.hex() + "62010000 f1"
        # ISZERO, PUSH1 0, SSTORE.
        "15 6000 55"
    )
    pre = _delegated(ENABLED, Account(CALLER, outer), Account(INNER, inner))
    result = run(call(CALLER, gas=GAS_LIMIT), pre)
    assert result.succeeded is True
    assert account_of(result, CALLER).storage == ({} if written else {0: 1})
    expected = DISABLED + NEW_DELEGATE if written else ENABLED + DELEGATE
    assert account_of(result, AUTHORITY).code == expected


# EIP-7851, SETSELFDELEGATE: pending indicators are written when a top-level frame ends.
# A top-level frame that reverts or halts writes none.
@pytest.mark.parametrize("end", ["60006000fd", "fe"], ids=["revert", "halt"])
def test_pending_indicator_follows_the_top_level_frame(end: str) -> None:
    code = _call_authority(NEW_DELEGATE) + bytes.fromhex("50" + end)
    result = run(call(CALLER, gas=GAS_LIMIT), _delegated(ENABLED, Account(CALLER, code)))
    assert result.succeeded is False
    assert account_of(result, AUTHORITY).code == ENABLED + DELEGATE


def test_code_is_unchanged_until_the_top_level_frame_ends() -> None:
    # EIP-7851, SETSELFDELEGATE: until the write, EXTCODECOPY of the authority observes its code.
    copy = bytes.fromhex(
        # Size 23, offset 0, destination 32, PUSH20 the authority, EXTCODECOPY.
        "6017 6000 6020"
        "73" + AUTHORITY.hex() + "3c"
        # PUSH1 32, MLOAD, PUSH1 0, SSTORE.
        "6020 51 6000 55"
    )
    code = _call_authority(NEW_DELEGATE) + bytes.fromhex("50") + copy
    result = run(call(CALLER, gas=GAS_LIMIT), _delegated(ENABLED, Account(CALLER, code)))
    assert result.succeeded is True
    observed = int.from_bytes((ENABLED + DELEGATE).ljust(32, b"\0"), "big")
    assert account_of(result, CALLER).storage == {0: observed}
    assert account_of(result, AUTHORITY).code == DISABLED + NEW_DELEGATE


def _second_set_cost(prefix: bytes, first: bytes, second: bytes) -> int:
    """The gas between two GAS instructions around the second of two calls to the authority."""
    code = (
        _call_authority(first)
        # POP, GAS.
        + bytes.fromhex("505a")
        + _call_authority(second)
        # POP, GAS, SWAP1, SUB, PUSH1 0, SSTORE.
        + bytes.fromhex("505a9003600055")
    )
    result = run(call(CALLER, gas=GAS_LIMIT), _delegated(prefix, Account(CALLER, code)))
    assert result.succeeded is True
    assert account_of(result, AUTHORITY).code == DISABLED + second
    return account_of(result, CALLER).storage[0]


def test_write_gas_compares_with_the_pending_indicator() -> None:
    # EIP-7851, SETSELFDELEGATE: once an indicator is pending, the next one is compared with it.
    # The second record equals the pending one, so it costs the access alone.
    same_as_pending = _second_set_cost(ENABLED, NEW_DELEGATE, NEW_DELEGATE)
    # The second record equals the code but not the pending one, so it is charged the write.
    same_as_code = _second_set_cost(DISABLED, NEW_DELEGATE, DELEGATE)
    # The second record differs from both.
    new = _second_set_cost(ENABLED, NEW_DELEGATE, DELEGATE)
    assert same_as_code - same_as_pending == SETSELFDELEGATE_WRITE_GAS
    assert new == same_as_code


def test_disabled_sender_is_rejected() -> None:
    # EIP-7851, Validation: a transaction that an ECDSA-disabled sender signs is invalid.
    pre = state(Account(DELEGATE, b"\x00"), sender=Account(SENDER, DISABLED + DELEGATE, 10**18))
    message = f"senderNotEoa (sender := 0x{SENDER.hex()})"
    with raises(transactions.TransactionError, message):
        run(call(DELEGATE, gas=GAS_LIMIT), pre)


def test_enabled_sender_is_accepted() -> None:
    # EIP-7851, Validation: only code that starts with 0xef0101 makes the sender invalid.
    pre = state(Account(DELEGATE, b"\x00"), sender=Account(SENDER, ENABLED + DELEGATE, 10**18))
    assert run(call(DELEGATE, gas=GAS_LIMIT), pre).succeeded is True


# The authority of the authorizations, whose key signs them.
AUTHORITY_KEY: Final = bytes(31) + b"\x05"
SIGNING_AUTHORITY: Final = address(AUTHORITY_KEY)


def _authorization(target: bytes) -> list[Item]:
    """EIP-7702: the authority's authorization on chain 1, with nonce 0, to delegate to `target`."""
    unsigned: list[Item] = [int_bytes(CHAIN_ID), target, b""]
    signature = sign(AUTHORITY_KEY, keccak256(b"\x05" + rlp.encode(unsigned)))
    r, s, y_parity = signature[:32], signature[32:64], signature[64]
    return [*unsigned, int_bytes(y_parity), r.lstrip(b"\0"), s.lstrip(b"\0")]


# EIP-7851, Validation: an authorization signed by an ECDSA-disabled authority is skipped.
# EIP-7702 applies one from an ECDSA-enabled authority: it sets the code and the nonce.
# An authorization to the zero address clears the code.
@pytest.mark.parametrize(
    "prefix, target, after",
    [
        (DISABLED, NEW_DELEGATE, (0, DISABLED + DELEGATE)),
        (DISABLED, bytes(20), (0, DISABLED + DELEGATE)),
        (ENABLED, NEW_DELEGATE, (1, ENABLED + NEW_DELEGATE)),
        (ENABLED, bytes(20), (1, b"")),
    ],
    ids=["disabled", "disabled-to-zero", "enabled", "enabled-to-zero"],
)
def test_authorization_of_a_disabled_authority(
    prefix: bytes, target: bytes, after: tuple[int, bytes]
) -> None:
    fields: list[Item] = [
        int_bytes(CHAIN_ID),
        b"",
        b"\x01",
        b"\x0a",
        int_bytes(GAS_LIMIT),
        DELEGATE,
        b"",
        b"",
        [],
        [_authorization(target)],
    ]
    pre = state(Account(SIGNING_AUTHORITY, prefix + DELEGATE), Account(DELEGATE, b"\x00"))
    result = run(signed(4, fields), pre)
    assert result.succeeded is True
    authority = account_of(result, SIGNING_AUTHORITY)
    assert (authority.nonce, authority.code) == after
