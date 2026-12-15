"""Test-vector generator: `recover`."""

import pytest
from py_ecc.secp256k1 import secp256k1 as reference

from dumper import hex_str, write_case
from ethlib.cryptography import secp256k1
from ethlib.errors import Secp256k1Error
from raising import raises

from . import wycheproof

# For each valid signature of the Wycheproof P1363 set, id 0 or 1 must return the test's key.
#
# The exception is a signature whose `R` has `x = r + n`, possible only when `r + n < p`.
# Only the ids 2 and 3 reach that `R`, and Ethereum does not use them.
# Wycheproof builds two such signatures, tests 115 and 247.
#
# Each id writes a case: the key it returns, or null when it returns none.

VALID = [c for c in wycheproof.cases(wycheproof.P1363) if c[4]]

# The field modulus and the group order, from SEC 2 v2 §2.4.1.
P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141


def _recover(msg_hash: bytes, signature: bytes, recovery_id: int) -> bytes | None:
    # No point `R` with that parity, or a key at infinity, is a rejection.
    try:
        return secp256k1.recover(msg_hash, signature, recovery_id)
    except ValueError:
        return None


@pytest.mark.parametrize(
    "tc_id, public_key, msg_hash, signature, valid", VALID, ids=[f"tc{c[0]}" for c in VALID]
)
def test_recover(tc_id, public_key, msg_hash, signature, valid) -> None:
    keys = [_recover(msg_hash, signature, i) for i in (0, 1)]
    # The signer's key is among the two, unless `R` may have `x = r + n`.
    r = int.from_bytes(signature[:32], "big")
    assert public_key in keys or r + N < P
    # The two ids never give the same key.
    assert keys[0] is None or keys[1] is None or keys[0] != keys[1]
    # Every key recovered verifies the signature.
    for key in keys:
        assert key is None or secp256k1.verify(key, msg_hash, signature)
    for i, key in enumerate(keys):
        write_case(
            "secp256k1",
            "recover",
            f"recover_wycheproof_p1363_{tc_id}_{i}",
            {
                "input": {
                    "msg_hash": hex_str(msg_hash),
                    "signature": hex_str(signature),
                    "recovery_id": i,
                },
                "output": None if key is None else hex_str(key),
            },
        )


# The generator `G` of SEC 2 v2 §2.4.1: its `x` is below `n`, and its `y` is even.
G_X = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798


@pytest.mark.parametrize("s", [1, 0x55555555, N - 1])
def test_recover_rejects_key_at_infinity(s: int) -> None:
    # With `r = x(G)` and id 0, SEC 1 v2 §4.1.6 step 1.3 takes `R = G`.
    # A hash `e = s` then gives `Q = r^(-1) (s G - e G) = O`, which is no public key.
    msg_hash, signature = s.to_bytes(32, "big"), G_X.to_bytes(32, "big") + s.to_bytes(32, "big")
    with raises(Secp256k1Error, "the point at infinity is not a public key") as error:
        secp256k1.recover(msg_hash, signature, 0)
    assert error.value.code == 6
    # Id 1 takes `R = -G`, so `Q = -2 r^(-1) s G`, computed here with py_ecc.
    q = reference.multiply(reference.G, (-2 * pow(G_X, -1, N) * s) % N)
    expected = b"\x04" + q[0].to_bytes(32, "big") + q[1].to_bytes(32, "big")
    assert secp256k1.recover(msg_hash, signature, 1) == expected


def test_recovery_id_out_of_range() -> None:
    _, _, msg_hash, signature, _ = VALID[0]
    with raises(ValueError, "bad recovery id: 2, expected 0 or 1"):
        secp256k1.recover(msg_hash, signature, 2)
