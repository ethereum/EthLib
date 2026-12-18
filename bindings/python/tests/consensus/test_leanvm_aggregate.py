"""The leanVM aggregate check of the bindings against two real proofs of a surround vote."""

import sys
from collections.abc import Callable
from hashlib import sha256
from importlib.util import find_spec
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import Mock, patch

import pytest

from ethlib.consensus import _aggregate
from raising import raises

PROOFS = Path(__file__).resolve().parents[4] / "tests" / "cryptography" / "leanvm_aggregate"
NAMES = ("first", "second")
WITH_LEANVM = pytest.mark.skipif(find_spec("py_lean_pq") is None, reason="needs ethlib[pq]")

Claims = list[tuple[bytes, bytes]]


def claims() -> dict[str, Claims]:
    """The key and message pairs of each proof, in the order of its attesters."""
    pairs: dict[str, Claims] = {name: [] for name in NAMES}
    for line in (PROOFS / "claims.txt").read_text().splitlines():
        if line.startswith("#"):
            continue
        name, _, key, message = line.split()
        pairs[name].append((bytes.fromhex(key), bytes.fromhex(message)))
    return pairs


def proof(name: str) -> bytes:
    return (PROOFS / f"{name}.bin").read_bytes()


def flip(data: bytes, offset: int) -> bytes:
    changed = bytearray(data)
    changed[offset] ^= 1
    return bytes(changed)


def test_digests() -> None:
    lines = (PROOFS / "SHA256SUMS").read_text().splitlines()
    assert [line for line in lines if not line.startswith("#")] == [
        f"{sha256((PROOFS / name).read_bytes()).hexdigest()}  {name}"
        for name in ("claims.txt", "first.bin", "second.bin")
    ]


def test_claims_hold_four_keys_and_one_message_each() -> None:
    pairs = claims()
    # Both votes are by the same four validators, on two different messages.
    keys = [[key for key, _ in pairs[name]] for name in NAMES]
    messages = [{message for _, message in pairs[name]} for name in NAMES]
    for group in pairs.values():
        assert len(group) == 4
        for key, message in group:
            assert len(key) == len(message) == 40
            assert message[32:] == bytes(8)
    assert len(set(keys[0])) == 4
    assert keys[0] == keys[1]
    assert len(messages[0]) == len(messages[1]) == 1
    assert messages[0] != messages[1]


@WITH_LEANVM
@pytest.mark.parametrize("name", NAMES)
def test_direct_and_recursive_proofs(name: str) -> None:
    # The first proof aggregates the signatures, the second a child aggregate of them.
    assert _aggregate.verify(proof(name), claims()[name]) is True


@WITH_LEANVM
@pytest.mark.parametrize(("name", "other"), [("first", "second"), ("second", "first")])
def test_proofs_bind_the_keys_and_message(name: str, other: str) -> None:
    pairs = claims()
    encoded = proof(name)
    # The same four validators signed a different message in the other vote.
    assert _aggregate.verify(encoded, pairs[other]) is False
    # Change the last byte of each 40-byte field, including the padding of the message.
    (key, message), *rest = pairs[name]
    assert _aggregate.verify(encoded, [(flip(key, -1), message), *rest]) is False
    assert _aggregate.verify(encoded, [(key, flip(message, -1)), *rest]) is False
    assert _aggregate.verify(encoded, rest) is False


@WITH_LEANVM
@pytest.mark.parametrize(
    "edit",
    [
        pytest.param(lambda data: flip(data, -1), id="last_byte"),
        pytest.param(lambda data: flip(data, 0), id="first_byte"),
        pytest.param(lambda data: data[:-1], id="short"),
        pytest.param(lambda data: data + b"\0", id="trailing_byte"),
        pytest.param(lambda data: b"", id="empty"),
    ],
)
@pytest.mark.parametrize("name", NAMES)
def test_invalid_proof_bytes(name: str, edit: Callable[[bytes], bytes]) -> None:
    assert _aggregate.verify(edit(proof(name)), claims()[name]) is False


def test_missing_verifier() -> None:
    with patch.dict(sys.modules, py_lean_pq=None):
        with raises(
            ModuleNotFoundError,
            "PQ aggregate verification requires Python 3.11 or later and the ethlib[pq] extra",
        ):
            _aggregate.verify(proof("first"), claims()["first"])


def test_missing_dependency_of_the_verifier() -> None:
    class MissingDependency:
        """Fail the import of the verifier as a missing dependency of it would."""

        def find_spec(self, name: str, path: object, target: object = None) -> None:
            if name == "py_lean_pq":
                raise ModuleNotFoundError("No module named 'dependency'", name="dependency")

    with (
        patch.dict(sys.modules),
        patch.object(sys, "meta_path", [MissingDependency(), *sys.meta_path]),
        raises(ModuleNotFoundError, "No module named 'dependency'"),
    ):
        # The verifier must not come from an earlier import.
        sys.modules.pop("py_lean_pq", None)
        _aggregate.verify(proof("first"), claims()["first"])


@pytest.mark.parametrize("protocol", [5, 6, 9])
def test_wrong_protocol(protocol: int) -> None:
    # Even protocol 9, with the same key and message sizes, uses a different key order.
    with patch.dict(sys.modules, py_lean_pq=SimpleNamespace(PROTOCOL_VERSION=protocol)):
        with raises(RuntimeError, "PQ aggregate verification requires leanVM protocol 12"):
            _aggregate.verify(proof("first"), claims()["first"])


def test_verifier_setup_error() -> None:
    # The verifier also uses its proof exception for backend failures.
    backend = SimpleNamespace(
        PROTOCOL_VERSION=12,
        LeanPqError=RuntimeError,
        Aggregate=SimpleNamespace(from_bytes=Mock(side_effect=RuntimeError("setup failed"))),
    )
    with patch.dict(sys.modules, py_lean_pq=backend):
        with raises(RuntimeError, "setup failed"):
            _aggregate.verify(proof("first"), claims()["first"])
