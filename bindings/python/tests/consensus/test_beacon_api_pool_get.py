"""The Beacon API GET pool endpoints, against the fields of the pinned SSZ static cases."""

from pathlib import Path
from typing import Any

import pytest

from ethlib import consensus
from ethlib.networking import snappy
from raising import raises

from .containers import FORKS

SSZ_STATIC = Path(__file__).resolve().parents[4] / "tests/consensus/ssz_static/minimal"

# The minimal preset: committees in a slot, and members of the payload timeliness committee.
MAX_COMMITTEES_PER_SLOT = 4
PTC_SIZE = 16

# An attestation is the offset of its aggregation bits, its data, then its signature.
# The data starts with its slot and its committee index, of 8 bytes each.
DATA = 4
# From Electra the committee bits follow the 128 bytes of the data and the 96 of the signature.
COMMITTEE_BITS = DATA + 128 + 96

# A payload attestation is its aggregation bits, then its data: a block root, then a slot.
PAYLOAD_SLOT = PTC_SIZE // 8 + 32

# The objects that the endpoints without a filter list, with the type of each.
UNFILTERED = {
    "attester_slashings": "AttesterSlashing",
    "proposer_slashings": "ProposerSlashing",
    "voluntary_exits": "SignedVoluntaryExit",
    "bls_to_execution_changes": "SignedBLSToExecutionChange",
}


def _objects(fork: str, type_name: str) -> list[bytes]:
    """The SSZ bytes of each static case of a type, in a fixed order."""
    root = SSZ_STATIC / fork / "ssz_static" / type_name
    cases = sorted(root.glob("*/case_*/serialized.ssz_snappy"))
    assert cases
    return [snappy.decompress(case.read_bytes()) for case in cases]


def _uint(data: bytes, offset: int) -> int:
    return int.from_bytes(data[offset : offset + 8], "little")


def _committees(fork: str, attestation: bytes) -> list[int]:
    """The committees that an attestation names, read from its bytes."""
    if fork in ("phase0", "deneb"):
        return [_uint(attestation, DATA + 8)]
    # One byte holds the committee bits of the minimal preset, the first bit in its lowest bit.
    bits = attestation[COMMITTEE_BITS]
    return [index for index in range(MAX_COMMITTEES_PER_SLOT) if bits >> index & 1]


def _absent(values: list[int]) -> int:
    """The least value that is not among some values."""
    return next(value for value in range(len(values) + 1) if value not in values)


def _json(fork: str, type_name: str, objects: list[bytes]) -> list[dict[str, Any]]:
    return [consensus.api_json("minimal", FORKS[fork], type_name, item) for item in objects]


def _pool(fork: str, endpoint: str, items: list[bytes], **filters: int) -> dict[str, Any]:
    return consensus.api_pool("minimal", FORKS[fork], endpoint, items, **filters)


@pytest.mark.parametrize("fork", ["phase0", "deneb", "electra", "gloas"])
def test_pool_attestations(fork: str) -> None:
    pool = _objects(fork, "Attestation")
    slots = sorted({_uint(item, DATA) for item in pool})
    indices = sorted({index for item in pool for index in _committees(fork, item)})
    absent_slot = _absent(slots)
    # The first index past the committee bits, or an index that no data of the pool holds.
    absent_index = _absent([*indices, *range(MAX_COMMITTEES_PER_SLOT)])
    # Every value that the pool holds, and one that it does not.
    for slot in [None, *slots, absent_slot]:
        for index in [None, *indices, absent_index]:
            filters = {
                key: value
                for key, value in (("slot", slot), ("committee_index", index))
                if value is not None
            }
            kept = [
                item
                for item in pool
                if slot in (None, _uint(item, DATA))
                and (index is None or index in _committees(fork, item))
            ]
            assert _pool(fork, "attestations", pool, **filters) == {
                "version": fork,
                "data": _json(fork, "Attestation", kept),
            }


def test_pool_attestations_filters_cut() -> None:
    # This guards the cases: each filter keeps some attestations of the pool and leaves others.
    for fork in ["phase0", "electra"]:
        pool = _objects(fork, "Attestation")
        assert len({_uint(item, DATA) for item in pool}) > 1
        assert len({tuple(_committees(fork, item)) for item in pool}) > 1


def test_pool_attestations_several_committees() -> None:
    # From Electra an aggregate in the pool can name several committees, and each one finds it.
    pool = _objects("electra", "Attestation")
    wide = next(item for item in pool if len(_committees("electra", item)) > 1)
    for index in _committees("electra", wide):
        data = _pool("electra", "attestations", [wide], committee_index=index)["data"]
        assert data == _json("electra", "Attestation", [wide])


@pytest.mark.parametrize("fork", ["gloas", "heze"])
def test_pool_payload_attestations(fork: str) -> None:
    pool = _objects(fork, "PayloadAttestation")
    slots = sorted({_uint(item, PAYLOAD_SLOT) for item in pool})
    # Every slot that the pool holds, and one that it does not.
    for slot in [None, *slots, _absent(slots)]:
        kept = [item for item in pool if slot in (None, _uint(item, PAYLOAD_SLOT))]
        filters = {} if slot is None else {"slot": slot}
        assert _pool(fork, "payload_attestations", pool, **filters) == {
            "version": fork,
            "data": _json(fork, "PayloadAttestation", kept),
        }


def test_pool_payload_attestations_slots_cut() -> None:
    # This guards the cases: slot 0 keeps some payload attestations and leaves others.
    slots = [_uint(item, PAYLOAD_SLOT) for item in _objects("gloas", "PayloadAttestation")]
    assert 0 in slots
    assert any(slot != 0 for slot in slots)


def test_pool_payload_attestations_before_gloas() -> None:
    message = "payload attestations is not in a state before gloas"
    with raises(consensus.ConsensusError, message) as error:
        _pool("fulu", "payload_attestations", [])
    assert error.value.code == 400


@pytest.mark.parametrize(("endpoint", "type_name"), UNFILTERED.items())
@pytest.mark.parametrize("fork", ["capella", "electra", "gloas"])
def test_pool_unfiltered(fork: str, endpoint: str, type_name: str) -> None:
    pool = _objects(fork, type_name)
    response = _pool(fork, endpoint, pool)
    data = _json(fork, type_name, pool)
    # Only the attester slashings answer names the version of its fork.
    if endpoint == "attester_slashings":
        assert response == {"version": fork, "data": data}
    else:
        assert response == {"data": data}


@pytest.mark.parametrize("endpoint", UNFILTERED)
def test_pool_unfiltered_takes_no_slot(endpoint: str) -> None:
    with raises(consensus.ConsensusError, f"the {endpoint} endpoint takes no slot") as error:
        _pool("capella", endpoint, [], slot=0)
    assert error.value.code == 0


def test_pool_payload_attestations_take_no_committee() -> None:
    message = "the payload_attestations endpoint takes no committee index"
    with raises(consensus.ConsensusError, message) as error:
        _pool("gloas", "payload_attestations", [], committee_index=0)
    assert error.value.code == 0


@pytest.mark.parametrize("filters", [{}, {"slot": 0}])
def test_pool_unknown_endpoint(filters: dict[str, int]) -> None:
    # The name of the endpoint is checked before its filters.
    with raises(consensus.ConsensusError, "no pool endpoint is named sync_committees") as error:
        _pool("gloas", "sync_committees", [], **filters)
    assert error.value.code == 0
