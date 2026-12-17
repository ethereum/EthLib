"""EthLib against the pinned BLS and hash-to-curve vectors."""

import random
from pathlib import Path

import pytest
from eth_typing import BLSPubkey
from py_ecc.bls.g2_primitives import G1_to_pubkey, pubkey_to_G1
from py_ecc.optimized_bls12_381 import add

import yaml_values
from ethlib import JsonValue
from ethlib.cryptography import bls
from json_values import as_bool, as_int, as_list, as_object, as_str
from raising import raises

# The BLS cases come from `ethereum/bls12-381-tests` v0.1.2.
# They are `sign`, `verify`, `aggregate`, `fast_aggregate_verify` and `aggregate_verify`.
# They also cover `batch_verify`, which gives no scalars, so the test draws them.
# They also cover `deserialization_G1`, `deserialization_G2` and `hash_to_G2`.
# The `eth_aggregate_pubkeys` and `eth_fast_aggregate_verify` cases have another source.
# They come from the general tests of `ethereum/consensus-specs` v1.7.0-beta.6.
# The `hash_to_curve` cases come from RFC 9380, Appendices J.10.1, K.1 and K.2.
#
# These tests write nothing, so the digests keep their upstream provenance.

ROOT = Path(__file__).resolve().parents[4] / "tests" / "cryptography"


def documents(kind: str, handler: str) -> list[tuple[str, JsonValue]]:
    """The name and the document of each case of a handler."""
    paths = sorted((ROOT / kind / handler).glob("*/data.yaml"))
    assert paths, f"no cases for {kind}/{handler}"
    return [(p.parent.name, yaml_values.load(p)) for p in paths]


def cases(kind: str, handler: str) -> list[pytest.ParameterSet]:
    return [pytest.param(document, id=name) for name, document in documents(kind, handler)]


def b(hex_str: str) -> bytes:
    return bytes.fromhex(hex_str.removeprefix("0x"))


@pytest.mark.parametrize("case", cases("bls", "sign"))
def test_sign(case: JsonValue) -> None:
    sk, msg = b(as_str(case, "input", "privkey")), b(as_str(case, "input", "message"))
    if as_object(case)["output"] is None:
        with raises(ValueError, "invalid secret key"):
            bls.sign(sk, msg)
    else:
        assert bls.sign(sk, msg) == b(as_str(case, "output"))


@pytest.mark.parametrize("case", cases("bls", "verify"))
def test_verify(case: JsonValue) -> None:
    i = as_object(case, "input")
    signature = b(as_str(i, "signature"))
    assert bls.verify(b(as_str(i, "pubkey")), b(as_str(i, "message")), signature) == as_bool(
        case, "output"
    )


@pytest.mark.parametrize("case", cases("bls", "aggregate"))
def test_aggregate(case: JsonValue) -> None:
    sigs = [b(as_str(s)) for s in as_list(case, "input")]
    if as_object(case)["output"] is None:
        with raises(ValueError, "empty signature list"):
            bls.aggregate(sigs)
    else:
        assert bls.aggregate(sigs) == b(as_str(case, "output"))


@pytest.mark.parametrize("case", cases("bls", "fast_aggregate_verify"))
def test_fast_aggregate_verify(case: JsonValue) -> None:
    i = as_object(case, "input")
    pks = [b(as_str(pk)) for pk in as_list(i, "pubkeys")]
    message, signature = b(as_str(i, "message")), b(as_str(i, "signature"))
    assert bls.fast_aggregate_verify(pks, message, signature) == as_bool(case, "output")


@pytest.mark.parametrize("case", cases("bls", "aggregate_verify"))
def test_aggregate_verify(case: JsonValue) -> None:
    i = as_object(case, "input")
    pks = [b(as_str(pk)) for pk in as_list(i, "pubkeys")]
    msgs = [b(as_str(m)) for m in as_list(i, "messages")]
    assert bls.aggregate_verify(pks, msgs, b(as_str(i, "signature"))) == as_bool(case, "output")


# The order `r` of the groups, and so of the scalars.
R = 0x73EDA753299D7D483339D80809A1D80553BDA402FFFE5BFEFFFFFFFF00000001


def scalars(rng: random.Random, count: int) -> list[bytes]:
    """Nonzero 64-bit scalars, as 32 big-endian bytes."""
    return [rng.randrange(1, 2**64).to_bytes(32, "big") for _ in range(count)]


def batch_sets(case: JsonValue) -> tuple[list[bytes], list[bytes], list[bytes]]:
    """The keys, the messages and the signatures of a batch case."""
    i = as_object(case, "input")
    pks = [b(as_str(x)) for x in as_list(i, "pubkeys")]
    msgs = [b(as_str(x)) for x in as_list(i, "messages")]
    sigs = [b(as_str(x)) for x in as_list(i, "signatures")]
    return pks, msgs, sigs


def batch_case(name: str) -> tuple[list[bytes], list[bytes], list[bytes]]:
    """The sets of the batch case of that name."""
    return batch_sets(dict(documents("bls", "batch_verify"))[name])


@pytest.mark.parametrize("case", cases("bls", "batch_verify"))
def test_batch_verify(case: JsonValue) -> None:
    # The cases give no scalars, so each one runs with several seeded draws.
    pks, msgs, sigs = batch_sets(case)
    rng = random.Random(0)
    for _ in range(4):
        assert bls.batch_verify(pks, msgs, sigs, scalars(rng, len(pks))) == as_bool(case, "output")


def test_batch_verify_forged_needs_scalars() -> None:
    # The forged signatures `S1 + S'` and `S2 - S'` each fail alone.
    #
    # With every scalar equal to 1, the batch is the plain sum, and `S'` cancels.
    pks, msgs, sigs = batch_case("batch_verify_invalid_forged_signature_set")
    assert not any(bls.verify(*s) for s in zip(pks, msgs, sigs, strict=True))
    one = (1).to_bytes(32, "big")
    assert bls.batch_verify(pks, msgs, sigs, [one, one])
    assert not bls.batch_verify(pks, msgs, sigs, [one, (2).to_bytes(32, "big")])


def test_batch_verify_shapes() -> None:
    # An empty batch, or lists of different lengths, does not verify.
    pks, msgs, sigs = batch_case("batch_verify_valid_multiple_signature_set")
    one = (1).to_bytes(32, "big")
    assert bls.batch_verify(pks, msgs, sigs, [one, one])
    assert not bls.batch_verify([], [], [], [])
    assert not bls.batch_verify(pks, msgs, sigs, [one])
    assert not bls.batch_verify(pks, msgs[:1], sigs, [one, one])
    # A key, a signature or a scalar of the wrong size does not verify.
    assert not bls.batch_verify([pks[0][:47], pks[1]], msgs, sigs, [one, one])
    assert not bls.batch_verify(pks, msgs, [sigs[0], sigs[1][:95]], [one, one])
    assert not bls.batch_verify(pks, msgs, sigs, [one, bytes(31)])
    # A scalar of at least `r` is an error.
    with raises(bls.BlsError, "non-canonical field element"):
        bls.batch_verify(pks, msgs, sigs, [one, R.to_bytes(32, "big")])
    # A set may appear twice in a batch.
    assert bls.batch_verify(pks * 2, msgs * 2, sigs * 2, [one] * 4)


def test_batch_verify_zero_scalar() -> None:
    # A zero scalar would remove its set from the check, so the batch rejects it.
    pks, msgs, sigs = batch_case("batch_verify_valid_multiple_signature_set")
    one = (1).to_bytes(32, "big")
    assert not bls.batch_verify(pks, msgs, sigs, [one, bytes(32)])
    # The second set carries the signature of the first message, so it does not verify.
    wrong = [sigs[0], sigs[0]]
    assert not bls.verify(pks[1], msgs[1], wrong[1])
    # A zero scalar on it would drop it from the check, and the batch would pass.
    assert not bls.batch_verify(pks, msgs, wrong, [one, bytes(32)])


# The error of each aggregation case without an output.
# The list is empty, or its one key fails key validation: a bad encoding or the point at infinity.
AGGREGATE_PUBKEYS_ERRORS = {
    "eth_aggregate_pubkeys_empty_list": ("empty pubkey list", 1),
    "eth_aggregate_pubkeys_infinity_pubkey": ("invalid pubkey at index 0", 3),
    "eth_aggregate_pubkeys_x40_pubkey": ("invalid pubkey at index 0", 3),
    "eth_aggregate_pubkeys_zero_pubkey": ("invalid pubkey at index 0", 3),
}


@pytest.mark.parametrize(
    "name, case",
    [
        pytest.param(name, document, id=name)
        for name, document in documents("bls", "eth_aggregate_pubkeys")
    ],
)
def test_eth_aggregate_pubkeys(name: str, case: JsonValue) -> None:
    pubkeys = [b(as_str(pk)) for pk in as_list(case, "input")]
    if as_object(case)["output"] is None:
        message, code = AGGREGATE_PUBKEYS_ERRORS[name]
        with raises(bls.BlsError, message) as error:
            bls.eth_aggregate_pubkeys(pubkeys)
        assert error.value.code == code
    else:
        assert bls.eth_aggregate_pubkeys(pubkeys) == b(as_str(case, "output"))


@pytest.mark.parametrize("case", cases("bls", "eth_fast_aggregate_verify"))
def test_eth_fast_aggregate_verify(case: JsonValue) -> None:
    # Unlike the plain verification, an empty key list accepts the G2 point at infinity.
    i = as_object(case, "input")
    pks = [b(as_str(pk)) for pk in as_list(i, "pubkeys")]
    message, signature = b(as_str(i, "message")), b(as_str(i, "signature"))
    assert bls.eth_fast_aggregate_verify(pks, message, signature) == as_bool(case, "output")


@pytest.mark.parametrize("case", cases("hash_to_curve", "expand_message_xmd"))
def test_expand_message_xmd(case: JsonValue) -> None:
    i = as_object(case, "input")
    out = bls.expand_message_xmd(
        b(as_str(i, "msg")), b(as_str(i, "dst")), as_int(i, "len_in_bytes")
    )
    assert out == b(as_str(case, "output"))


@pytest.mark.parametrize("case", cases("hash_to_curve", "hash_to_g2"))
def test_hash_to_g2(case: JsonValue) -> None:
    i, o = as_object(case, "input"), as_object(case, "output")
    expected = b"".join(b(as_str(c)) for c in as_list(o, "x") + as_list(o, "y"))
    assert bls.hash_to_g2(b(as_str(i, "msg")), b(as_str(i, "dst"))) == expected


# The error of each failing deserialization case.
# The point is malformed, off the curve, or on the curve but outside the subgroup of order r.
#
# The G1 case with the infinity flag cleared reads as x = 0.
# Since 0^3 + 4 = 2^2, it decodes to an affine point on the curve, outside the subgroup.
# In G2, x = 0 gives y^2 = 4(1 + i), which has no square root, so that case is off the curve.
DESERIALIZATION_ERRORS = {
    ("G1", "deserialization_fails_not_in_G1"): ("point not in subgroup", 7),
    ("G1", "deserialization_fails_infinity_with_false_b_flag"): ("point not in subgroup", 7),
    ("G2", "deserialization_fails_not_in_G2"): ("point not in subgroup", 7),
}


DECODE = {"G1": (bls.decode_g1, "pubkey"), "G2": (bls.decode_g2, "signature")}


@pytest.mark.parametrize(
    "group, name, case",
    [
        pytest.param(group, name, document, id=f"{group}-{name}")
        for group in DECODE
        for name, document in documents("bls", f"deserialization_{group}")
    ],
)
def test_deserialization(group: str, name: str, case: JsonValue) -> None:
    decode, field = DECODE[group]
    data = b(as_str(case, "input", field))
    if as_bool(case, "output"):
        # A valid encoding decodes, and its canonical encoding is the input itself.
        assert decode(data) == data
        return
    message, code = DESERIALIZATION_ERRORS.get(
        (group, name), (f"invalid {group} point", 4 if group == "G1" else 5)
    )
    with raises(bls.BlsError, message) as error:
        decode(data)
    assert error.value.code == code


@pytest.mark.parametrize("case", cases("bls", "hash_to_G2"))
def test_hash_to_g2_bls_tests(case: JsonValue) -> None:
    # The messages are ASCII text, hashed under the test DST of RFC 9380, Appendix J.10.1.
    # Each coordinate is written as its two Fp components, c0 then c1.
    dst = b"QUUX-V01-CS02-with-BLS12381G2_XMD:SHA-256_SSWU_RO_"
    out = as_object(case, "output")
    expected = b"".join(b(c) for c in as_str(out, "x").split(",") + as_str(out, "y").split(","))
    assert bls.hash_to_g2(as_str(case, "input", "msg").encode(), dst) == expected


# The G1 point at infinity, in its one canonical compressed encoding.
G1_INFINITY = b"\xc0" + b"\x00" * 47

# The failing G1 deserialization cases whose point still lies on the curve.
# Only the subgroup check refuses them, and the G1 operations make no such check.
ON_CURVE_OUTSIDE_G1 = {
    "deserialization_fails_not_in_G1",
    "deserialization_fails_infinity_with_false_b_flag",
}


@pytest.mark.parametrize("case", cases("bls", "deserialization_G1"))
def test_key_validate(case: JsonValue) -> None:
    # Key validation decodes as deserialization does, and also refuses the point at infinity.
    pubkey = b(as_str(case, "input", "pubkey"))
    assert bls.key_validate(pubkey) == (as_bool(case, "output") and pubkey != G1_INFINITY)


@pytest.mark.parametrize("case", cases("bls", "deserialization_G1"))
def test_bytes48_to_g1(case: JsonValue, request: pytest.FixtureRequest) -> None:
    data = b(as_str(case, "input", "pubkey"))
    if as_bool(case, "output") or request.node.callspec.id in ON_CURVE_OUTSIDE_G1:
        # A point of the curve decodes, and its canonical encoding is the input itself.
        assert bls.bytes48_to_g1(data) == data
        return
    with raises(bls.BlsError, "invalid G1 point") as error:
        bls.bytes48_to_g1(data)
    assert error.value.code == 4


def verify_pubkeys() -> set[bytes]:
    paths = (ROOT / "bls" / "verify").glob("*/data.yaml")
    return {b(as_str(yaml_values.load(p), "input", "pubkey")) for p in paths}


@pytest.mark.parametrize("case", cases("bls", "sign"))
def test_sk_to_pk(case: JsonValue) -> None:
    sk = b(as_str(case, "input", "privkey"))
    if as_object(case)["output"] is None:
        with raises(bls.BlsError, "invalid secret key") as error:
            bls.sk_to_pk(sk)
        assert error.value.code == 13
        return
    # The keys of the signing cases are the public keys of the verification cases.
    pk = bls.sk_to_pk(sk)
    assert pk in verify_pubkeys()
    assert bls.verify(pk, b(as_str(case, "input", "message")), b(as_str(case, "output")))


# The aggregation cases with a result: the others refuse a key that the addition does not check.
SUMS = [
    pytest.param(document, id=name)
    for name, document in documents("bls", "eth_aggregate_pubkeys")
    if as_object(document)["output"] is not None
]


@pytest.mark.parametrize("case", SUMS)
def test_g1_add_sums_pubkeys(case: JsonValue) -> None:
    # An aggregate public key is the sum of the keys, so a fold of the addition gives it.
    pubkeys = [b(as_str(pk)) for pk in as_list(case, "input")]
    total = G1_INFINITY
    for pk in pubkeys:
        total = bls.g1_add(total, pk)
    assert total == b(as_str(case, "output"))


# The finite public keys of the verification cases; one more case gives the point at infinity.
FINITE_PUBKEYS = sorted(verify_pubkeys() - {G1_INFINITY})


@pytest.mark.parametrize("pubkey", FINITE_PUBKEYS, ids=lambda pk: pk.hex()[:16])
def test_g1_neg(pubkey: bytes) -> None:
    # A finite point and its negation differ, and their sum is the point at infinity.
    neg = bls.g1_neg(pubkey)
    assert neg != pubkey
    assert bls.g1_neg(neg) == pubkey
    assert bls.g1_add(pubkey, neg) == G1_INFINITY


def test_g1_infinity_is_neutral() -> None:
    assert bls.g1_neg(G1_INFINITY) == G1_INFINITY
    for pk in FINITE_PUBKEYS:
        assert bls.g1_add(pk, G1_INFINITY) == pk
        assert bls.g1_add(G1_INFINITY, pk) == pk


def test_g1_operations_skip_the_subgroup_check() -> None:
    # The pinned point lies on the curve, outside the subgroup of order r.
    path = ROOT / "bls" / "deserialization_G1" / "deserialization_fails_not_in_G1" / "data.yaml"
    point = b(as_str(yaml_values.load(path), "input", "pubkey"))
    assert not bls.key_validate(point)
    assert bls.bytes48_to_g1(point) == point
    assert bls.g1_neg(bls.g1_neg(point)) == point
    assert bls.g1_add(point, bls.g1_neg(point)) == G1_INFINITY
    assert bls.g1_add(point, G1_INFINITY) == point
    # Its double, by the reference, which decodes it without the subgroup check too.
    decoded = pubkey_to_G1(BLSPubkey(point))
    assert bls.g1_add(point, point) == G1_to_pubkey(add(decoded, decoded))
