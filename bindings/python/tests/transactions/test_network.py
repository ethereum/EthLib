"""The network form of transactions with blobs, built from blobs and proofs of the KZG bindings."""

# No upstream suite holds network forms, so each case is built here.
# The KZG bindings that make the commitments and the proofs run their own pinned vectors.

import hashlib
from collections.abc import Callable
from functools import cache

from ethlib.cryptography import keccak, kzg
from ethlib.execution import transactions
from ethlib.serialization import rlp
from raising import raises


def _blob(seed: int) -> bytes:
    """A blob whose field elements are small integers, so each one is below the modulus."""
    return b"".join((seed + i).to_bytes(32, "big") for i in range(kzg.FIELD_ELEMENTS_PER_BLOB))


def _versioned_hash(commitment: bytes) -> bytes:
    return b"\x01" + hashlib.sha256(commitment).digest()[1:]


def _int(n: int) -> bytes:
    return n.to_bytes((n.bit_length() + 7) // 8, "big")


def _body(hashes: list[rlp.Item]) -> list[rlp.Item]:
    """The fourteen fields of a blob transaction, with a dummy signature."""
    return [
        _int(1),
        _int(0),
        _int(1),
        _int(10),
        _int(21000),
        b"\x11" * 20,
        _int(0),
        b"",
        [],
        _int(1),
        hashes,
        _int(0),
        _int(1),
        _int(1),
    ]


@cache
def _blobs() -> tuple[list[bytes], list[bytes]]:
    blobs = [_blob(1), _blob(2)]
    return blobs, [kzg.blob_to_kzg_commitment(b) for b in blobs]


@cache
def _blob_proofs() -> list[bytes]:
    blobs, commitments = _blobs()
    return [kzg.compute_blob_kzg_proof(b, c) for b, c in zip(blobs, commitments, strict=True)]


@cache
def _cell_proofs() -> list[bytes]:
    blobs, _ = _blobs()
    return [p for b in blobs for p in kzg.compute_cells_and_kzg_proofs(b)[1]]


def _dencun(
    body: list[rlp.Item], blobs: list[bytes], commitments: list[bytes], proofs: list[bytes]
) -> bytes:
    return b"\x03" + rlp.encode([body, blobs, commitments, proofs])


def _fusaka(
    body: list[rlp.Item],
    blobs: list[bytes],
    commitments: list[bytes],
    proofs: list[bytes],
    version: int = 1,
) -> bytes:
    return b"\x03" + rlp.encode([body, _int(version), blobs, commitments, proofs])


def _check_raises(
    fork: str,
    network: bytes,
    code: int,
    message: str,
    *,
    check: Callable[[str, bytes], bytes] = transactions.network_check,
) -> None:
    with raises(transactions.TransactionError, message) as info:
        check(fork, network)
    assert info.value.code == code


def test_dencun() -> None:
    blobs, commitments = _blobs()
    body = _body([_versioned_hash(c) for c in commitments])
    tx = transactions.network_check("dencun", _dencun(body, blobs, commitments, _blob_proofs()))
    # The transaction alone is the type, then the fourteen fields, as a block holds it.
    assert tx == b"\x03" + rlp.encode(body)
    assert transactions.tx_hash("dencun", tx) == keccak.keccak256(tx)


def test_fusaka() -> None:
    blobs, commitments = _blobs()
    body = _body([_versioned_hash(c) for c in commitments])
    assert len(_cell_proofs()) == kzg.CELLS_PER_EXT_BLOB * len(blobs)
    tx = transactions.network_check("fusaka", _fusaka(body, blobs, commitments, _cell_proofs()))
    assert tx == b"\x03" + rlp.encode(body)


def test_form_of_the_other_fork() -> None:
    blobs, commitments = _blobs()
    body = _body([_versioned_hash(c) for c in commitments])
    # Each fork reads only its own list: four items before Fusaka, five from it.
    _check_raises(
        "fusaka",
        _dencun(body, blobs, commitments, _blob_proofs()),
        3,
        "decoding: wrongFieldCount 5 4",
    )
    _check_raises(
        "dencun",
        _fusaka(body, blobs, commitments, _cell_proofs()),
        3,
        "decoding: wrongFieldCount 4 5",
    )


def test_before_dencun() -> None:
    blobs, commitments = _blobs()
    body = _body([_versioned_hash(c) for c in commitments])
    _check_raises(
        "shapella",
        _dencun(body, blobs, commitments, _blob_proofs()),
        2,
        "unsupportedType (type := 3)",
    )


def test_wrong_version() -> None:
    blobs, commitments = _blobs()
    body = _body([_versioned_hash(c) for c in commitments])
    _check_raises(
        "fusaka",
        _fusaka(body, blobs, commitments, _cell_proofs(), version=2),
        101,
        "wrapper version 2 is not 1",
    )


def test_count_mismatch() -> None:
    blobs, commitments = _blobs()
    body = _body([_versioned_hash(c) for c in commitments])
    _check_raises(
        "dencun",
        _dencun(body, blobs, commitments, _blob_proofs()[:1]),
        102,
        "2 versioned hashes, 2 blobs, 2 commitments and 1 proofs do not match",
    )
    _check_raises(
        "fusaka",
        _fusaka(body, blobs, commitments, _cell_proofs()[:-1]),
        102,
        "2 versioned hashes, 2 blobs, 2 commitments and 255 proofs do not match",
    )
    _check_raises(
        "dencun",
        _dencun(_body([_versioned_hash(commitments[0])]), blobs, commitments, _blob_proofs()),
        102,
        "1 versioned hashes, 2 blobs, 2 commitments and 2 proofs do not match",
    )


def test_versioned_hash_mismatch() -> None:
    blobs, commitments = _blobs()
    body = _body([_versioned_hash(c) for c in reversed(commitments)])
    _check_raises(
        "dencun",
        _dencun(body, blobs, commitments, _blob_proofs()),
        103,
        f"commitment 0 hashes to 0x{_versioned_hash(commitments[0]).hex()}, "
        f"not to 0x{_versioned_hash(commitments[-1]).hex()}",
    )


def test_proof_rejected() -> None:
    blobs, commitments = _blobs()
    body = _body([_versioned_hash(c) for c in commitments])
    _check_raises(
        "dencun",
        _dencun(body, blobs, commitments, _blob_proofs()[::-1]),
        105,
        "the proofs do not verify",
    )
    proofs = _cell_proofs()
    swapped = proofs[1:2] + proofs[:1] + proofs[2:]
    _check_raises(
        "fusaka", _fusaka(body, blobs, commitments, swapped), 105, "the proofs do not verify"
    )


# EIP-8070: PooledTransactions of eth/72 writes the blobs of the network form as [], 0xc0.
# The commitments and the cell proofs are sent unchanged, so they keep the counts of EIP-7594.


def _elided_check_raises(fork: str, network: bytes, code: int, message: str) -> None:
    _check_raises(fork, network, code, message, check=transactions.elided_check)


def test_elided() -> None:
    _, commitments = _blobs()
    body = _body([_versioned_hash(c) for c in commitments])
    tx = transactions.elided_check("fusaka", _fusaka(body, [], commitments, _cell_proofs()))
    assert tx == b"\x03" + rlp.encode(body)


def test_elided_blobs_as_a_byte_string() -> None:
    # EIP-8070: the blobs must not be the empty byte string, 0x80.
    # The list of blobs then fails to decode, before any check of eth/72.
    _, commitments = _blobs()
    body = _body([_versioned_hash(c) for c in commitments])
    network = b"\x03" + rlp.encode([body, _int(1), b"", commitments, _cell_proofs()])
    _elided_check_raises("fusaka", network, 3, "decoding: bytesAsList")


def test_elided_with_blobs() -> None:
    blobs, commitments = _blobs()
    body = _body([_versioned_hash(c) for c in commitments])
    _elided_check_raises(
        "fusaka",
        _fusaka(body, blobs, commitments, _cell_proofs()),
        106,
        "the form of eth/72 holds 2 blobs, where it must elide them",
    )


def test_elided_count_mismatch() -> None:
    _, commitments = _blobs()
    body = _body([_versioned_hash(c) for c in commitments])
    _elided_check_raises(
        "fusaka",
        _fusaka(body, [], commitments, _cell_proofs()[:-1]),
        102,
        "2 versioned hashes, 0 blobs, 2 commitments and 255 proofs do not match",
    )
    _elided_check_raises(
        "fusaka",
        _fusaka(body, [], commitments[:1], _cell_proofs()),
        102,
        "2 versioned hashes, 0 blobs, 1 commitments and 256 proofs do not match",
    )


def test_elided_versioned_hash_mismatch() -> None:
    _, commitments = _blobs()
    body = _body([_versioned_hash(c) for c in reversed(commitments)])
    _elided_check_raises(
        "fusaka",
        _fusaka(body, [], commitments, _cell_proofs()),
        103,
        f"commitment 0 hashes to 0x{_versioned_hash(commitments[0]).hex()}, "
        f"not to 0x{_versioned_hash(commitments[-1]).hex()}",
    )


def test_elided_first_versioned_hash_mismatch() -> None:
    # The first pair matches, so the error names the second commitment.
    _, commitments = _blobs()
    body = _body([_versioned_hash(commitments[0])] * 2)
    _elided_check_raises(
        "fusaka",
        _fusaka(body, [], commitments, _cell_proofs()),
        103,
        f"commitment 1 hashes to 0x{_versioned_hash(commitments[1]).hex()}, "
        f"not to 0x{_versioned_hash(commitments[0]).hex()}",
    )


def test_elided_before_fusaka() -> None:
    _, commitments = _blobs()
    body = _body([_versioned_hash(c) for c in commitments])
    network = _fusaka(body, [], commitments, _cell_proofs())
    _elided_check_raises("dencun", network, 0, "no elided blob transaction at dencun")
    _elided_check_raises("pectra", network, 0, "no elided blob transaction at pectra")


def test_elided_after_hegota() -> None:
    _, commitments = _blobs()
    body = _body([_versioned_hash(c) for c in commitments])
    network = _fusaka(body, [], commitments, _cell_proofs())
    _elided_check_raises("pq", network, 0, "fork pq not yet specified")


# EIP-8141: a frame transaction with blobs travels in the form of EIP-7594, after its type 6.


def _frame_body(hashes: list[rlp.Item]) -> list[rlp.Item]:
    """The seven fields of a frame transaction, with no frame."""
    return [_int(1), [], _int(0), b"\x11" * 20, [], [_int(10), _int(1)], hashes]


def _frame(body: list[rlp.Item], blobs: list[bytes], commitments: list[bytes]) -> bytes:
    return b"\x06" + rlp.encode([body, _int(1), blobs, commitments, _cell_proofs()])


def test_frame() -> None:
    blobs, commitments = _blobs()
    body = _frame_body([_versioned_hash(c) for c in commitments])
    tx = transactions.network_check("hegota", _frame(body, blobs, commitments))
    # The transaction alone is the type 6, then the seven fields, as a block holds it.
    assert tx == b"\x06" + rlp.encode(body)


def test_frame_elided() -> None:
    _, commitments = _blobs()
    body = _frame_body([_versioned_hash(c) for c in commitments])
    tx = transactions.elided_check("hegota", _frame(body, [], commitments))
    assert tx == b"\x06" + rlp.encode(body)


def test_frame_before_hegota() -> None:
    blobs, commitments = _blobs()
    body = _frame_body([_versioned_hash(c) for c in commitments])
    _check_raises("glamsterdam", _frame(body, blobs, commitments), 2, "unsupportedType (type := 6)")


def test_frame_without_blobs() -> None:
    # A frame transaction without versioned hashes has no network form.
    network = b"\x06" + rlp.encode([_frame_body([]), _int(1), [], [], []])
    message = "a frame transaction without versioned hashes has no network form"
    _check_raises("hegota", network, 107, message)
    _elided_check_raises("hegota", network, 107, message)


def test_frame_versioned_hash_mismatch() -> None:
    blobs, commitments = _blobs()
    body = _frame_body([_versioned_hash(c) for c in reversed(commitments)])
    _check_raises(
        "hegota",
        _frame(body, blobs, commitments),
        103,
        f"commitment 0 hashes to 0x{_versioned_hash(commitments[0]).hex()}, "
        f"not to 0x{_versioned_hash(commitments[-1]).hex()}",
    )


def test_frame_with_assert_frame() -> None:
    # An ASSERT frame of EIP-7906 needs the provisional fork in the network form, as in a block.
    blobs, commitments = _blobs()
    assert_frame: rlp.Item = [_int(4), _int(0), b"", [_int(100_000), _int(0)], _int(0), b""]
    body = _frame_body([_versioned_hash(c) for c in commitments])
    body[4] = [assert_frame]
    network = _frame(body, blobs, commitments)
    message = "frameDecoding (EthLib.Execution.FrameTransactions.FrameDecodeError.unknownMode 4)"
    _check_raises("hegota", network, 17, message)
    _elided_check_raises("hegota", _frame(body, [], commitments), 17, message)
    assert transactions.network_check("provisional", network) == b"\x06" + rlp.encode(body)
