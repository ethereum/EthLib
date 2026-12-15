"""The draft operations against `py_ecc.bls.G2ProofOfPossession`, writing no vectors."""

import hashlib

import pytest
from eth_typing import BLSPubkey, BLSSignature
from py_ecc.bls import G2ProofOfPossession as RefBls
from py_ecc.bls.g2_primitives import G1_to_pubkey, pubkey_to_G1
from py_ecc.optimized_bls12_381 import G1, add, multiply, neg

from ethlib.cryptography import bls
from raising import raises

from . import fixtures


def sk_bytes(sk: int) -> bytes:
    return sk.to_bytes(32, "big")


R = 0x73EDA753299D7D483339D80809A1D80553BDA402FFFE5BFEFFFFFFFF00000001


@pytest.mark.parametrize("sk", fixtures.PRIVKEYS)
@pytest.mark.parametrize("msg", fixtures.MESSAGES + [b"", b"abc" * 50])
def test_sign_matches_reference(sk: int, msg: bytes) -> None:
    sig = bls.sign(sk_bytes(sk), msg)
    assert sig == RefBls.Sign(sk, msg)
    assert bls.verify(fixtures.sk_to_pk(sk), msg, sig)


@pytest.mark.parametrize("sk", [0, R, R + 1])
def test_sign_rejects_out_of_range_key(sk: int) -> None:
    with raises(ValueError, "invalid secret key"):
        bls.sign(sk_bytes(sk), fixtures.SAMPLE_MESSAGE)


def test_sign_rejects_short_key() -> None:
    with raises(ValueError, "invalid secret key"):
        bls.sign(b"\x01" * 31, fixtures.SAMPLE_MESSAGE)


def test_verify_rejects() -> None:
    sk = fixtures.PRIVKEYS[0]
    pk = fixtures.sk_to_pk(sk)
    sig = RefBls.Sign(sk, fixtures.SAMPLE_MESSAGE)
    assert not bls.verify(pk, fixtures.MESSAGES[0], sig)
    assert not bls.verify(fixtures.sk_to_pk(fixtures.PRIVKEYS[1]), fixtures.SAMPLE_MESSAGE, sig)
    assert not bls.verify(pk[:-1], fixtures.SAMPLE_MESSAGE, sig)
    assert not bls.verify(pk, fixtures.SAMPLE_MESSAGE, sig[:-1])
    assert not bls.verify(
        fixtures.G1_POINT_AT_INFINITY, fixtures.SAMPLE_MESSAGE, fixtures.G2_POINT_AT_INFINITY
    )


def test_aggregate_matches_reference() -> None:
    sigs = [
        RefBls.Sign(sk, msg) for sk, msg in zip(fixtures.PRIVKEYS, fixtures.MESSAGES, strict=True)
    ]
    for n in range(1, len(sigs) + 1):
        # The reference types its signatures as BLSSignature, and a list is invariant.
        signatures: list[bytes] = list(sigs[:n])
        assert bls.aggregate(signatures) == RefBls.Aggregate(sigs[:n])
    assert bls.aggregate([fixtures.G2_POINT_AT_INFINITY]) == fixtures.G2_POINT_AT_INFINITY


def test_aggregate_rejects() -> None:
    with raises(ValueError, "empty signature list"):
        bls.aggregate([])
    with raises(ValueError, "invalid G2 point"):
        bls.aggregate([fixtures.ZERO_SIGNATURE])


def test_aggregate_verify() -> None:
    pks = [fixtures.sk_to_pk(sk) for sk in fixtures.PRIVKEYS]
    sig = RefBls.Aggregate(
        [RefBls.Sign(sk, m) for sk, m in zip(fixtures.PRIVKEYS, fixtures.MESSAGES, strict=True)]
    )
    assert bls.aggregate_verify(pks, fixtures.MESSAGES, sig)
    assert not bls.aggregate_verify(pks, fixtures.MESSAGES[::-1], sig)
    assert not bls.aggregate_verify(pks[:-1], fixtures.MESSAGES, sig)
    assert not bls.aggregate_verify([], [], fixtures.G2_POINT_AT_INFINITY)


def test_fast_aggregate_verify() -> None:
    pks = [fixtures.sk_to_pk(sk) for sk in fixtures.PRIVKEYS]
    sig = RefBls.Aggregate([RefBls.Sign(sk, fixtures.SAMPLE_MESSAGE) for sk in fixtures.PRIVKEYS])
    assert bls.fast_aggregate_verify(pks, fixtures.SAMPLE_MESSAGE, sig)
    assert not bls.fast_aggregate_verify(pks[:-1], fixtures.SAMPLE_MESSAGE, sig)
    # Unlike the Ethereum wrapper, the draft rejects an empty key list.
    assert not bls.fast_aggregate_verify([], fixtures.SAMPLE_MESSAGE, fixtures.G2_POINT_AT_INFINITY)


@pytest.mark.parametrize("sk", fixtures.PRIVKEYS)
def test_proof_of_possession(sk: int) -> None:
    proof = bls.pop_prove(sk_bytes(sk))
    assert proof == RefBls.PopProve(sk)
    assert bls.pop_verify(fixtures.sk_to_pk(sk), proof)
    # A signature on the public key under the signing DST is not a proof.
    assert not bls.pop_verify(fixtures.sk_to_pk(sk), RefBls.Sign(sk, fixtures.sk_to_pk(sk)))
    assert not bls.pop_verify(fixtures.sk_to_pk(sk + 1), proof)


@pytest.mark.parametrize(
    "length, message",
    [
        (-1, "can't convert negative int to unsigned"),
        (2**64, "int too big to convert"),
        (2**64 + 32, "int too big to convert"),
    ],
)
def test_expand_message_xmd_length_out_of_range(length: int, message: str) -> None:
    # A length that does not fit in 64 bits is an error, not a length modulo 2^64.
    with raises(OverflowError, message):
        bls.expand_message_xmd(b"msg", b"dst", length)


# The tag of the expand_message_xmd test vectors of RFC 9380, Appendix K.1.
XMD_DST = b"QUUX-V01-CS02-with-expander-SHA256-128"


def rfc_expand_message_xmd(msg: bytes, dst: bytes, len_in_bytes: int) -> bytes:
    """The expansion of RFC 9380 §5.3.1 with SHA-256, for a tag of at most 255 bytes."""
    # Step 1: `ell = ceil(len_in_bytes / b_in_bytes)`, with `b_in_bytes = 32`.
    ell = -(-len_in_bytes // 32)
    # Step 3: `DST_prime = DST || I2OSP(len(DST), 1)`.
    dst_prime = dst + bytes([len(dst)])
    # Steps 4 to 6: `msg_prime = Z_pad || msg || l_i_b_str || I2OSP(0, 1) || DST_prime`.
    msg_prime = bytes(64) + msg + len_in_bytes.to_bytes(2, "big") + b"\x00" + dst_prime
    # Step 7: `b_0 = H(msg_prime)`.
    b_0 = hashlib.sha256(msg_prime).digest()
    # Step 8: `b_1 = H(b_0 || I2OSP(1, 1) || DST_prime)`.
    blocks = [hashlib.sha256(b_0 + b"\x01" + dst_prime).digest()]
    # Steps 9 and 10: `b_i = H(strxor(b_0, b_(i - 1)) || I2OSP(i, 1) || DST_prime)`.
    for i in range(2, ell + 1):
        mixed = bytes(x ^ y for x, y in zip(b_0, blocks[-1], strict=True))
        blocks.append(hashlib.sha256(mixed + bytes([i]) + dst_prime).digest())
    # Steps 11 and 12: the first `len_in_bytes` bytes of `b_1 || ... || b_ell`.
    return b"".join(blocks)[:len_in_bytes]


def test_expand_message_xmd_longest_output() -> None:
    # RFC 9380 §5.3.1, step 2: `ell = ceil(len_in_bytes / 32)` is at most 255, so 255 * 32 = 8160.
    expected = rfc_expand_message_xmd(b"abc", XMD_DST, 8160)
    assert bls.expand_message_xmd(b"abc", XMD_DST, 8160) == expected


def test_expand_message_xmd_rejects_one_byte_more() -> None:
    # RFC 9380 §5.3.1, step 2: 8161 bytes need `ell = 256` blocks, so the expansion aborts.
    with raises(bls.BlsError, "expand_message_xmd too many blocks: 256") as error:
        bls.expand_message_xmd(b"abc", XMD_DST, 8161)
    assert error.value.code == 11


def test_expand_message_xmd_tag_of_255_bytes() -> None:
    # RFC 9380 §5.3.1, step 3 writes the length of the tag in one byte, so 255 bytes fit as is.
    # The vectors of Appendix K.2 pin the next length, a tag of 256 bytes that §5.3.3 hashes.
    tag = b"T" * 255
    expected = rfc_expand_message_xmd(b"abc", tag, 32)
    assert bls.expand_message_xmd(b"abc", tag, 32) == expected


def test_expand_message_xmd_rejects_empty_tag() -> None:
    # RFC 9380 §3.1, requirement 2: a tag has nonzero length.
    # The reference does not check this rule, so the RFC alone gives the verdict.
    with raises(bls.BlsError, "expand_message_xmd empty DST") as error:
        bls.expand_message_xmd(b"abc", b"", 32)
    assert error.value.code == 17


def test_aggregate_verify_key_and_its_negation() -> None:
    # The scheme of §3.3 of the draft lets two keys sign the same message.
    # The pairings of `PK` and `-PK` with `H(m)` cancel, and `e(P, O) = 1`.
    # So the signature at infinity verifies, and the reference agrees.
    pk = BLSPubkey(fixtures.sk_to_pk(fixtures.PRIVKEYS[0]))
    keys = [pk, G1_to_pubkey(neg(pubkey_to_G1(pk)))]
    messages = [fixtures.SAMPLE_MESSAGE, fixtures.SAMPLE_MESSAGE]
    signature = fixtures.G2_POINT_AT_INFINITY
    assert RefBls.AggregateVerify(keys, messages, BLSSignature(signature))
    assert bls.aggregate_verify(keys, messages, signature)


def test_fast_aggregate_verify_key_and_its_negation() -> None:
    # §3.3.4 sums the keys to the identity, and step 4 of CoreVerify (§2.7) runs KeyValidate.
    # KeyValidate (§2.5) rejects the identity, where AggregateVerify validates each key alone.
    pk = BLSPubkey(fixtures.sk_to_pk(fixtures.PRIVKEYS[0]))
    keys = [pk, G1_to_pubkey(neg(pubkey_to_G1(pk)))]
    signature = fixtures.G2_POINT_AT_INFINITY
    assert not RefBls.FastAggregateVerify(keys, fixtures.SAMPLE_MESSAGE, BLSSignature(signature))
    assert not bls.fast_aggregate_verify(keys, fixtures.SAMPLE_MESSAGE, signature)
    # With a key list that is not empty, the Ethereum wrapper gives the verdict of the draft.
    assert not bls.eth_fast_aggregate_verify(keys, fixtures.SAMPLE_MESSAGE, signature)


# Keys at the ends of the range [1, r - 1], beside the keys of the fixtures.
KEYS = [1, 2, R - 1, *fixtures.PRIVKEYS]


@pytest.mark.parametrize("sk", KEYS)
def test_sk_to_pk_matches_reference(sk: int) -> None:
    assert bls.sk_to_pk(sk_bytes(sk)) == RefBls.SkToPk(sk)


@pytest.mark.parametrize("key", [sk_bytes(0), sk_bytes(R), sk_bytes(R + 1), b"\x01" * 31])
def test_sk_to_pk_rejects(key: bytes) -> None:
    with raises(bls.BlsError, "invalid secret key"):
        bls.sk_to_pk(key)


# Valid keys, their negations, the point at infinity, and inputs of the wrong form.
VALIDATE_CASES = [
    *(RefBls.SkToPk(sk) for sk in KEYS),
    *(G1_to_pubkey(neg(pubkey_to_G1(RefBls.SkToPk(sk)))) for sk in fixtures.PRIVKEYS),
    fixtures.G1_POINT_AT_INFINITY,
    fixtures.ZERO_PUBKEY,
    b"\x00" * 47,
    b"\x00" * 49,
]


@pytest.mark.parametrize("pubkey", VALIDATE_CASES, ids=lambda pk: pk.hex()[:16])
def test_key_validate_matches_reference(pubkey: bytes) -> None:
    assert bls.key_validate(pubkey) == RefBls.KeyValidate(BLSPubkey(pubkey))


def g1_bytes(k: int) -> bytes:
    """The compressed encoding of `k G`, by the reference."""
    return G1_to_pubkey(multiply(G1, k))


# Small, large and equal multiples, so that the addition meets doubling and cancellation.
MULTIPLES = [(1, 1), (1, 2), (3, 5), (7, R - 7), (2**200 + 3, 2**128 - 1), (R - 1, R - 2)]


@pytest.mark.parametrize(("a", "c"), MULTIPLES)
def test_g1_add_matches_reference(a: int, c: int) -> None:
    expected = G1_to_pubkey(add(multiply(G1, a), multiply(G1, c)))
    assert bls.g1_add(g1_bytes(a), g1_bytes(c)) == expected


@pytest.mark.parametrize("k", [1, 2, 5, R - 1, 2**255 % R])
def test_g1_neg_matches_reference(k: int) -> None:
    assert bls.g1_neg(g1_bytes(k)) == G1_to_pubkey(neg(multiply(G1, k)))


@pytest.mark.parametrize("point", [b"\x00" * 47, b"\x00" * 49, fixtures.ZERO_PUBKEY])
def test_g1_operations_reject_invalid_points(point: bytes) -> None:
    for call in (
        lambda: bls.bytes48_to_g1(point),
        lambda: bls.g1_neg(point),
        lambda: bls.g1_add(point, g1_bytes(1)),
        lambda: bls.g1_add(g1_bytes(1), point),
    ):
        with raises(bls.BlsError, "invalid G1 point") as error:
            call()
        assert error.value.code == 4
