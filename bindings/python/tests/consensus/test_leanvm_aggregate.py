"""Real leanVM proofs in both indexed attestations of a PQ attester slashing."""

import sys
from hashlib import sha256
from importlib.util import find_spec
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import Mock, patch

import pytest

from ethlib import consensus
from ethlib.consensus import _aggregate
from ethlib.networking import snappy
from raising import raises

from . import test_gossip_validation as gossip
from .ssz_bytes import container, uint

TESTS = Path(__file__).resolve().parents[4] / "tests"
PROOFS = TESTS / "cryptography/leanvm_aggregate"
MINIMAL = TESTS / "consensus/pq/minimal/pq"
CASE = MINIMAL / "operations/attester_slashing/pyspec_tests/basic_surround"
WITH_LEANVM = pytest.mark.skipif(find_spec("py_lean_pq") is None, reason="needs ethlib[pq]")


def read(name: str, case: Path = CASE) -> bytes:
    return snappy.decompress((case / f"{name}.ssz_snappy").read_bytes())


def original_votes() -> tuple[bytes, bytes]:
    slashing = read("attester_slashing")
    start, middle = uint(slashing[:4]), uint(slashing[4:8])
    return slashing[start:middle], slashing[middle:]


def votes() -> tuple[bytes, bytes]:
    """Keep each original indexed attestation up to the offset of its proof."""
    first, second = original_votes()
    # The proof offset follows the attesting indices offset and 128 bytes of attestation data.
    return (
        first[: uint(first[132:136])] + (PROOFS / "first.bin").read_bytes(),
        second[: uint(second[132:136])] + (PROOFS / "second.bin").read_bytes(),
    )


def slashing(first: bytes, second: bytes) -> bytes:
    return container([("first", None), ("second", None)], {"first": first, "second": second})


def process(first: bytes, second: bytes, *, verify: bool = True) -> bytes:
    return consensus.process_operation(
        "minimal", "pq", "attester_slashing", read("pre"), slashing(first, second), verify=verify
    )


def flip(data: bytes, offset: int) -> bytes:
    changed = bytearray(data)
    changed[offset] ^= 1
    return bytes(changed)


def rejects(first: bytes, second: bytes, number: int) -> None:
    message = f"EthLib.Consensus.TransitionError.invalidIndexedAttestation {number}"
    with raises(consensus.TransitionError, message) as error:
        process(first, second)
    assert error.value.code == 16


def test_proof_digests() -> None:
    lines = (PROOFS / "SHA256SUMS").read_text().splitlines()
    assert [line for line in lines if not line.startswith("#")] == [
        f"{sha256((PROOFS / name).read_bytes()).hexdigest()}  {name}"
        for name in ("first.bin", "second.bin")
    ]


@WITH_LEANVM
def test_direct_and_recursive_proofs() -> None:
    assert process(*votes()) == read("post")


@WITH_LEANVM
def test_gossip_records_only_the_valid_slashing() -> None:
    """After each proof fails in turn, gossip must still accept the valid slashing once."""
    case = MINIMAL / (
        "networking/gossip_attester_slashing/pyspec_tests/gossip_attester_slashing__valid"
    )
    meta = gossip.gossip_meta(case)
    store = gossip.case_store("minimal", "pq", case, meta)
    assert store["verify"] is True

    first, second = votes()
    valid = slashing(first, second)
    # The last two bytes of each indexed attestation belong to its proof.
    unseen = slashing(flip(first, -2), second)
    messages = [
        (0, 0, slashing(flip(first, -1), second)),
        (0, 0, slashing(first, flip(second, -1))),
        (0, 0, valid),
        (0, 0, valid),
        # This message has new bytes and the same four validator indices.
        (0, 0, unseen),
    ]
    # The first four outcomes match the fixtures reject_invalid_stark_{1,2} and ignore_already_seen.
    assert consensus.gossip_validation(
        "minimal", "pq", topic=meta["topic"], messages=messages, **store
    ) == [
        ("reject", "invalid indexed attestation 1 stark"),
        ("reject", "invalid indexed attestation 2 stark"),
        ("valid", None),
        ("ignore", "all attester slashing indices already seen"),
        ("ignore", "all attester slashing indices already seen"),
    ]
    # Without the recorded indices, the same message must fail the first proof check.
    assert consensus.gossip_validation(
        "minimal", "pq", topic=meta["topic"], messages=[(0, 0, unseen)], **store
    ) == [("reject", "invalid indexed attestation 1 stark")]


@WITH_LEANVM
def test_protocol_6_accepts_votes_signed_at_the_same_leaf_for_two_targets() -> None:
    """The reference proofs bind the key and message without enforcing the EIP-8530 leaf rule."""
    import py_lean_pq

    # Record what Lean sends while the real verifier checks both proofs.
    with patch.object(_aggregate, "verify", wraps=_aggregate.verify) as verify:
        assert process(*votes()) == read("post")

    assert verify.call_count == 2
    keys = []
    messages = []
    for raw, call, target, name in zip(
        original_votes(), verify.call_args_list, (2, 1), ("first.bin", "second.bin"), strict=True
    ):
        proof, claims = call.args
        assert proof == (PROOFS / name).read_bytes()
        # The target epoch starts 88 bytes into the data after the four-byte indices offset.
        assert uint(raw[92:100]) == target
        signatures = raw[uint(raw[132:136]) :]
        assert len(signatures) == 4 * 1894
        assert len(claims) == 4
        # Only the original signatures reveal the leaves used to generate the proofs.
        for i, (key, message) in enumerate(claims):
            signature = signatures[i * 1894 : (i + 1) * 1894]
            assert uint(signature[:4]) == 1
            py_lean_pq.xmss_verify(key, message, signature)
        keys.append({key for key, _ in claims})
        messages.append({message for _, message in claims})

    assert len(keys[0]) == 4
    assert keys[0] == keys[1]
    assert len(messages[0]) == len(messages[1]) == 1
    assert messages[0] != messages[1]


@WITH_LEANVM
def test_proofs_bind_the_keys_and_message() -> None:
    first, second = votes()
    # Replace validator 2 by validator 3, keeping the indices sorted and distinct.
    rejects(flip(first, uint(first[:4])), second, 1)
    # Change the head root after the offset, slot and committee index, preserving the surround.
    rejects(first, flip(second, 4 + 8 + 8), 2)


@WITH_LEANVM
def test_invalid_proof_bytes() -> None:
    first, second = votes()
    rejects(flip(first, -1), second, 1)
    # Change one coordinate of the deferred bytecode claim.
    rejects(first, flip(second, uint(second[132:136])), 2)
    rejects(first, second[:-1], 2)
    rejects(first + b"\0", second, 1)
    # An empty proof fails before leanVM can read the deferred claim.
    rejects(first[: uint(first[132:136])], second, 1)
    # The original vote carries four signatures end to end.
    rejects(*original_votes(), 1)


def test_missing_verifier() -> None:
    first, second = votes()
    with patch.dict(sys.modules, py_lean_pq=None):
        with raises(
            ModuleNotFoundError,
            "PQ aggregate verification requires Python 3.11 or later and the ethlib[pq] extra",
        ):
            process(first, second)
        assert process(flip(first, -1), second, verify=False) == read("post")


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
        process(*votes())


def test_first_verifier_error_stops_later_checks() -> None:
    # Both aggregates of this case carry a proof, and gossip validation goes on after a rejection.
    case = MINIMAL / (
        "networking/gossip_beacon_aggregate_and_proof/pyspec_tests/"
        "gossip_beacon_aggregate_and_proof__valid_two_aggregators_same_data"
    )
    calls: list[bytes] = []

    def fail(proof: bytes, claims: list[tuple[bytes, bytes]]) -> bool:
        calls.append(proof)
        raise LookupError("verifier failed")

    with patch.object(_aggregate, "verify", fail), raises(LookupError, "verifier failed"):
        gossip.gossip_outcomes("minimal", "pq", case, run=consensus.gossip_validation)
    assert len(calls) == 1


def test_block_without_attestations_needs_no_verifier() -> None:
    case = MINIMAL / "sanity/blocks/pyspec_tests/empty_proof_without_attestations"
    with patch.dict(sys.modules, py_lean_pq=None):
        post = consensus.state_transition(
            "minimal", "pq", read("pre", case), read("blocks_0", case)
        )
    assert post == read("post", case)


def test_wrong_protocol() -> None:
    with patch.dict(sys.modules, py_lean_pq=SimpleNamespace(PROTOCOL_VERSION=5)):
        with raises(RuntimeError, "PQ aggregate verification requires leanVM protocol 6"):
            process(*votes())


def test_verifier_setup_error() -> None:
    # The verifier also uses its proof exception for backend failures.
    backend = SimpleNamespace(
        PROTOCOL_VERSION=6,
        LeanPqError=RuntimeError,
        Aggregate=SimpleNamespace(from_bytes=Mock(side_effect=RuntimeError("setup failed"))),
    )
    with patch.dict(sys.modules, py_lean_pq=backend):
        with raises(RuntimeError, "setup failed"):
            process(*votes())
