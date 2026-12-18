"""The recovery id that the `v` of a legacy transaction or the parity of a typed one carries."""

# Each transaction is signed in the test, and only its `v` or its parity is then changed.

import pytest

from ethlib.cryptography.keccak import keccak256
from ethlib.cryptography.secp256k1 import address, sign
from ethlib.execution import transactions
from ethlib.serialization import rlp
from raising import raises

KEY = bytes(31) + b"\x01"
OTHER = b"\x11" * 20
# The code of an invalid signature.
INVALID_SIGNATURE = 5


def _int(n: int) -> bytes:
    return n.to_bytes((n.bit_length() + 7) // 8, "big")


# A transfer of 1 wei at a price of 10 per gas: nonce, gas price, gas, to, value and data.
LEGACY = [b"", _int(10), _int(21_000), OTHER, _int(1), b""]

# The same transfer as type 2 on chain 1, with an access list and no signature.
FEE_MARKET = [_int(1), b"", _int(1), _int(10), _int(21_000), OTHER, _int(1), b"", []]

# Homestead signs the six fields, and Pectra the nine of EIP-155, with the chain 1.
LEGACY_SIGNED_ITEMS = {"homestead": LEGACY, "pectra": [*LEGACY, _int(1), b"", b""]}

# Yellow Paper, Appendix F: `v = 27 + y` signs no chain, and EIP-155 `v = 35 + 2 c + y` the chain c.
LEGACY_V_BASE = {"homestead": 27, "pectra": 37}


def _legacy(fork: str, v: int | None = None) -> bytes:
    """A legacy transfer signed at `fork`, with `v` in place of its own when it is given."""
    signature = sign(KEY, keccak256(rlp.encode(LEGACY_SIGNED_ITEMS[fork])))
    r, s = signature[:32].lstrip(b"\0"), signature[32:64].lstrip(b"\0")
    own_v = LEGACY_V_BASE[fork] + signature[64]
    return rlp.encode([*LEGACY, _int(own_v if v is None else v), r, s])


def _fee_market(y_parity: int | None = None) -> bytes:
    """A type 2 transfer, with `y_parity` in place of its own parity when it is given."""
    signature = sign(KEY, keccak256(b"\x02" + rlp.encode(FEE_MARKET)))
    r, s = signature[:32].lstrip(b"\0"), signature[32:64].lstrip(b"\0")
    own_parity = signature[64]
    return b"\x02" + rlp.encode(
        [*FEE_MARKET, _int(own_parity if y_parity is None else y_parity), r, s]
    )


@pytest.mark.parametrize("fork", ["homestead", "pectra"])
def test_legacy_signature_recovers_the_signer(fork: str) -> None:
    assert transactions.recover_sender(fork, _legacy(fork)) == address(KEY)


# Yellow Paper, Appendix F: a legacy `T_w` is 27, 28, `2 beta + 35` or `2 beta + 36`.
# So no fork accepts a `v` from 29 to 34, before or after EIP-155.
@pytest.mark.parametrize("fork", ["homestead", "pectra"])
@pytest.mark.parametrize("v", range(29, 35))
def test_legacy_v_between_the_two_forms_is_rejected(fork: str, v: int) -> None:
    with raises(transactions.TransactionError, "invalidSignature") as error:
        transactions.recover_sender(fork, _legacy(fork, v))
    assert error.value.code == INVALID_SIGNATURE


# Yellow Paper, Appendix F: below 27 no fork takes a `v`.
@pytest.mark.parametrize("fork", ["homestead", "pectra"])
def test_legacy_v_below_27_is_rejected(fork: str) -> None:
    with raises(transactions.TransactionError, "invalidSignature") as error:
        transactions.recover_sender(fork, _legacy(fork, 26))
    assert error.value.code == INVALID_SIGNATURE


# EIP-155 starts at Spurious Dragon, so Homestead takes no `v` from 35 on.
@pytest.mark.parametrize("v", [35, 36, 37, 38])
def test_homestead_rejects_the_eip155_form(v: int) -> None:
    with raises(transactions.TransactionError, "invalidSignature") as error:
        transactions.recover_sender("homestead", _legacy("homestead", v))
    assert error.value.code == INVALID_SIGNATURE


# The other parity names the other point `R`, so it recovers another sender.
@pytest.mark.parametrize("fork", ["homestead", "pectra"])
def test_legacy_flipped_parity_recovers_another_sender(fork: str) -> None:
    y = sign(KEY, keccak256(rlp.encode(LEGACY_SIGNED_ITEMS[fork])))[64]
    flipped = LEGACY_V_BASE[fork] + 1 - y
    assert transactions.recover_sender(fork, _legacy(fork, flipped)) != address(KEY)


def test_typed_flipped_parity_recovers_another_sender() -> None:
    y = sign(KEY, keccak256(b"\x02" + rlp.encode(FEE_MARKET)))[64]
    assert transactions.recover_sender("pectra", _fee_market(1 - y)) != address(KEY)


def test_typed_signature_recovers_the_signer() -> None:
    assert transactions.recover_sender("pectra", _fee_market()) == address(KEY)


# Yellow Paper, Appendix F: the parity `T_y` of a typed transaction is 0 or 1.
@pytest.mark.parametrize("y_parity", [2, 3, 2**256 - 1])
def test_typed_parity_above_one_is_rejected(y_parity: int) -> None:
    with raises(transactions.TransactionError, "invalidSignature") as error:
        transactions.recover_sender("pectra", _fee_market(y_parity))
    assert error.value.code == INVALID_SIGNATURE
