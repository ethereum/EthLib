"""The hashes of frame transactions, against the vectors of EIP-8141."""

from pathlib import Path

import pytest

from ethlib.cryptography import keccak
from ethlib.errors import TransactionError
from ethlib.execution import transactions
from ethlib.execution.network import EthWireError, check_pooled, wire_hash
from ethlib.serialization import rlp
from frame_transactions import ELIDED_FLAG, Mode, int_bytes, signature_hash_40, signing_preimage
from json_values import as_list, as_object, as_str, load
from raising import raises
from rlp_items import as_list as fields_of

# EIP-8141, Test Cases, at the pin in tests/sources.toml.
# The two inputs marked invalid set ELIDED_FLAG, which the transaction decoder rejects.
VECTORS = Path(__file__).resolve().parent / "frame_hashes" / "eip8141_transaction_hash_vectors.json"
CASES = {as_str(entry, "name"): as_object(entry) for entry in as_list(load(VECTORS))}
COMPLETE = [name for name, value in CASES.items() if value.get("validTransaction") is not False]


def _bytes(name: str, field: str = "rawTransaction") -> bytes:
    return bytes.fromhex(as_str(CASES[name], field).removeprefix("0x"))


def _fields(raw: bytes) -> list[rlp.Item]:
    return fields_of(rlp.decode(raw[1:]))


@pytest.mark.parametrize("name", COMPLETE)
@pytest.mark.parametrize("fork", ["hegota", "provisional"])
def test_transaction_and_payload_hashes(name: str, fork: str) -> None:
    raw = _bytes(name)
    # RPC uses the signing hash, while peers request the exact proof bytes.
    assert transactions.tx_hash(fork, raw) == _bytes(name, "txHash") == _bytes(name, "sigHash")
    assert wire_hash(fork, rlp.encode(raw)) == _bytes(name, "payloadHash") == keccak.keccak256(raw)


@pytest.mark.parametrize("name", [*COMPLETE, "mixed-stripped"])
def test_signing_preimage(name: str) -> None:
    fields = _fields(_bytes(name))
    preimage = _bytes(name, "signingPreimage")
    assert signing_preimage(fields) == preimage
    assert signing_preimage(_fields(preimage)) == preimage
    assert signature_hash_40(fields) == _bytes(name, "wideSigHash")
    assert _bytes(name, "wideSigHash")[:32] == _bytes(name, "sigHash") == _bytes(name, "txHash")


def test_partially_elided_input_signs_the_complete_transaction() -> None:
    assert _bytes("mixed-stripped", "signingPreimage") == _bytes("mixed", "signingPreimage")
    assert _bytes("mixed-stripped", "txHash") == transactions.tx_hash("hegota", _bytes("mixed"))


@pytest.mark.parametrize("name", ["mixed-stripped", "elided-flag-set"])
def test_elided_input_is_never_a_transaction(name: str) -> None:
    raw = _bytes(name)
    message = "frameDecoding (EthLib.Execution.FrameTransactions.FrameDecodeError.reservedFlags 64)"
    with raises(TransactionError, message):
        transactions.tx_hash("hegota", raw)
    with raises(TransactionError, message):
        transactions.check("hegota", 1, raw)
    if name == "elided-flag-set":
        assert wire_hash("hegota", rlp.encode(raw)) == _bytes(name, "payloadHash")


@pytest.mark.parametrize("mode", list(Mode))
def test_elided_flag_is_reserved_in_every_mode(mode: Mode) -> None:
    fields = _fields(_bytes("mixed"))
    frame = fields_of(fields, 4, 0)
    frame[0] = int_bytes(mode)
    frame[1] = int_bytes(ELIDED_FLAG)
    message = "frameDecoding (EthLib.Execution.FrameTransactions.FrameDecodeError.reservedFlags 64)"
    with raises(TransactionError, message):
        transactions.tx_hash("hegota", b"\x06" + rlp.encode(fields))


@pytest.mark.parametrize(
    "data, rule",
    [
        (b"\x00\x00", "proofClaimLengths 0 0"),
        (b"\x1f\x20", "proofClaimLengths 31 32"),
        (b"\x41\x20", "proofClaimLengths 65 32"),
        (b"\x20\x1f", "proofClaimLengths 32 31"),
        (b"\x20\x41", "proofClaimLengths 32 65"),
        (b"\x20\x20", "proofDataLength 2"),
        (b"\x20\x20" + bytes(64), "proofZeroKey"),
    ],
)
def test_hash_and_static_validation_reject_the_same_claim(data: bytes, rule: str) -> None:
    # Fail at the second proof frame, checking both the index and error precedence.
    fields = _fields(_bytes("mixed"))
    fields_of(fields, 4, 1)[5] = data
    raw = b"\x06" + rlp.encode(fields)
    message = (
        "frame (EthLib.Execution.FrameTransactions.FrameError.invalidFrame 1 "
        f"(EthLib.Execution.FrameTransactions.FrameRule.{rule}))"
    )
    with raises(TransactionError, message) as hashed:
        transactions.tx_hash("hegota", raw)
    with raises(TransactionError, message) as checked:
        transactions.check("hegota", 1, raw)
    assert hashed.value.code == checked.value.code == 18


def test_replace_only_one_of_two_identical_proofs() -> None:
    fields = _fields(_bytes("mixed"))
    frames = fields_of(fields, 4)
    frames[1] = list(fields_of(frames, 0))
    before = b"\x06" + rlp.encode(fields)
    data = fields_of(frames, 1)[5]
    assert isinstance(data, bytes)
    fields_of(frames, 1)[5] = data[:-1] + b"\x02"
    after = b"\x06" + rlp.encode(fields)
    assert transactions.tx_hash("hegota", before) == transactions.tx_hash("hegota", after)
    assert wire_hash("hegota", rlp.encode(before)) != wire_hash("hegota", rlp.encode(after))


@pytest.mark.parametrize("length", [1, 4, 255, 256, 65_536])
def test_proof_length_is_part_of_the_identifier(length: int) -> None:
    raw = _bytes("empty-proof")
    fields = _fields(raw)
    frame = fields_of(fields, 4, 0)
    claim = frame[5]
    assert isinstance(claim, bytes)
    frame[5] = claim + bytes(length)
    changed = b"\x06" + rlp.encode(fields)
    hashed = transactions.tx_hash("hegota", changed)
    assert hashed == signature_hash_40(fields)[:32]
    assert hashed != transactions.tx_hash("hegota", raw)
    signed = _fields(signing_preimage(fields))
    assert fields_of(signed, 4, 0)[5] == claim + length.to_bytes(4, "big")


@pytest.mark.parametrize("name", ["replace-sighash-proof", "replace-explicit-proof"])
def test_request_only_accepts_the_announced_proof(name: str) -> None:
    raw, other = _bytes("mixed"), _bytes(name)
    tx_hash = transactions.tx_hash("hegota", raw)
    assert transactions.tx_hash("hegota", other) == tx_hash
    payload_hash = _bytes("mixed", "payloadHash")
    assert _bytes(name, "payloadHash") != payload_hash
    request = rlp.encode([b"\x01", [payload_hash]])
    response = rlp.encode([b"\x01", [raw]])
    check_pooled(69, "hegota", request, response)
    message = "transactions are not requested ones in the order of the request"
    with raises(EthWireError, message):
        check_pooled(69, "hegota", request, rlp.encode([b"\x01", [other]]))
    with raises(EthWireError, message):
        check_pooled(69, "hegota", rlp.encode([b"\x01", [tx_hash]]), response)


@pytest.mark.parametrize("name", COMPLETE)
@pytest.mark.parametrize("fork", ["hegota", "provisional"])
def test_nonce_keys_are_reserved(name: str, fork: str) -> None:
    # EIP-8141, Constraints: the nonce keys are reserved, so the transaction with one key fails.
    fields = _fields(_bytes(name))
    assert fields[1] == []
    fields[1] = [b"\x01"]
    message = "frame (EthLib.Execution.FrameTransactions.FrameError.reservedNonceKeys)"
    with raises(TransactionError, message):
        transactions.check(fork, 1, b"\x06" + rlp.encode(fields))
