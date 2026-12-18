"""The hashes of frame transactions, against the vectors of EIP-8141 and EIP-8250."""

from dataclasses import dataclass
from pathlib import Path

import pytest

from ethlib.cryptography import keccak
from ethlib.errors import TransactionError
from ethlib.execution import transactions
from ethlib.serialization import rlp
from frame_transactions import signature_hash_40
from json_values import as_list, as_str, load
from raising import raises

# The vectors of EIP-8141 and EIP-8250 at the pin in tests/sources.toml, copied byte for byte.
# They test hashing, not the validity of proofs.
VECTORS = Path(__file__).resolve().parent / "frame_hashes"


@dataclass(frozen=True, slots=True)
class Vector:
    """One hash vector of an EIP: a typed frame transaction and its hashes."""

    eip: int
    name: str
    raw: bytes
    sig_hash: bytes
    wide_sig_hash: bytes
    proof_digests: list[bytes]
    witness_hash: bytes
    tx_hash: bytes

    @property
    def nonce_keys(self) -> list[rlp.Item]:
        """The nonce keys of the transaction: its second field."""
        fields = rlp.decode(self.raw[1:])
        assert isinstance(fields, list)
        keys = fields[1]
        assert isinstance(keys, list)
        return keys


def _bytes(text: str) -> bytes:
    return bytes.fromhex(text.removeprefix("0x"))


def _vectors(eip: int) -> list[Vector]:
    entries = as_list(load(VECTORS / f"eip{eip}_transaction_hash_vectors.json"))
    return [
        Vector(
            eip=eip,
            name=as_str(entry, "name"),
            raw=_bytes(as_str(entry, "rawTransaction")),
            sig_hash=_bytes(as_str(entry, "sigHash")),
            wide_sig_hash=_bytes(as_str(entry, "wideSigHash")),
            proof_digests=[_bytes(as_str(d)) for d in as_list(entry, "proofDigests")],
            witness_hash=_bytes(as_str(entry, "witnessHash")),
            tx_hash=_bytes(as_str(entry, "txHash")),
        )
        for entry in entries
    ]


CASES = _vectors(8141) + _vectors(8250)
KEYED = [v for v in CASES if v.nonce_keys]


def _id(vector: Vector) -> str:
    return f"eip{vector.eip}-{vector.name}"


@pytest.mark.parametrize("vector", CASES, ids=_id)
@pytest.mark.parametrize("fork", ["hegota", "provisional"])
def test_transaction_hash(vector: Vector, fork: str) -> None:
    # EIP-8141, Transaction Hash: the hash of the signature hash and the witness hash.
    # So the vector's hash, which EthLib reproduces, also fixes EthLib's signature hash.
    preimage = b"\x06" + rlp.encode([vector.sig_hash, vector.witness_hash])
    assert keccak.keccak256(preimage) == vector.tx_hash
    assert keccak.keccak256(b"".join(vector.proof_digests)) == vector.witness_hash
    # Every fork from Hegotá decodes the seven fields, nonce keys or not.
    assert transactions.tx_hash(fork, vector.raw) == vector.tx_hash


@pytest.mark.parametrize("vector", CASES, ids=_id)
def test_signature_hash_40(vector: Vector) -> None:
    # EIP-8141, Signature Hash: SHAKE256 with 40 bytes of output, and the canonical hash its prefix.
    fields = rlp.decode(vector.raw[1:])
    assert isinstance(fields, list)
    assert signature_hash_40(fields) == vector.wide_sig_hash
    assert vector.wide_sig_hash[:32] == vector.sig_hash


def test_some_vectors_have_nonce_keys() -> None:
    assert [_id(v) for v in KEYED] == [
        "eip8250-single-key-empty-proof",
        "eip8250-mixed",
        "eip8250-different-keys",
        "eip8250-single-use",
        "eip8250-replace-sighash-proof",
        "eip8250-replace-explicit-proof",
    ]


@pytest.mark.parametrize("vector", KEYED, ids=_id)
def test_nonce_keys_are_reserved_at_hegota(vector: Vector) -> None:
    # EIP-8141, Constraints: the nonce keys must be empty until EIP-8250 activates.
    message = "frame (EthLib.Execution.FrameTransactions.FrameError.reservedNonceKeys)"
    with raises(TransactionError, message):
        transactions.check("hegota", 1, vector.raw)
