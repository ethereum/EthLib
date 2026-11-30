"""Generalized indices, Merkle proofs and chunk roots, against ssz-specs v0.1.0."""

import hashlib
from pathlib import Path
from typing import Any

import pytest

from ethlib import JsonValue
from ethlib.errors import SszError
from ethlib.serialization import ssz
from json_values import as_int, as_list, as_object, as_str, load
from raising import raises

FILES = Path(__file__).resolve().parents[4] / "tests" / "serialization" / "ssz_proofs"
CASES = as_object(load(FILES / "cases.json"))
TYPES = as_object(CASES, "types")
VALUES = {as_str(value, "name"): as_object(value) for value in as_list(CASES, "values")}

PATHS = [as_object(c) for c in as_list(CASES, "generalized_indices")]
INDICES = [c for c in PATHS if c["gindex"] is not None]
REFUSED_PATHS = [c for c in PATHS if c["gindex"] is None]
ALL_PROOFS = [
    (as_str(v, "name"), as_object(p))
    for v in as_list(CASES, "values")
    for p in as_list(v, "proofs")
]
PROOFS = [(name, p) for name, p in ALL_PROOFS if p["branch"] is not None]
REFUSED_PROOFS = [(name, p) for name, p in ALL_PROOFS if p["branch"] is None]
CHUNKS = [as_object(c) for c in as_list(CASES, "chunk_roots")]
ROOTS = [c for c in CHUNKS if c["root"] is not None]
REFUSED_CHUNKS = [c for c in CHUNKS if c["root"] is None]

ERR = "EthLib.Serialization.Ssz.Err."

# The message and the code of EthLib for each fault of the package.
# The message is filled from the fields of the case.
# The package calls an unknown field name, or a position given for a field, a missing field.
# It refuses a field name on another composite type as not a position, EthLib as a missing field.
# EthLib refuses these three when it reads the path, before any SSZ fault, so with code 0.
FAULTS = {
    "NO_SUCH_POSITION": ("path rejected: " + ERR + "noSuchPosition {step}", 47),
    "NO_SUCH_OPTION": ("path rejected: " + ERR + "noSuchOption {step}", 46),
    "NO_PARTS": ("path rejected: " + ERR + "noParts", 40),
    "NO_PARTS_MIXIN": ("path rejected: " + ERR + "noPartsMixin", 41),
    "NO_MIXIN": ("path rejected: " + ERR + "noMixin", 42),
    "NO_SUCH_FIELD": ("path: no field {step}", 0),
    "NOT_A_POSITION": ("path: no field {step}", 0),
    "NOT_A_GINDEX": ("proof rejected: " + ERR + "notAGindex {index}", 27),
    "ROOT_HAS_NO_BRANCH": ("proof rejected: " + ERR + "rootHasNoBranch", 28),
    "PATH_INTO_MIXIN": ("proof rejected: " + ERR + "pathIntoMixin", 36),
    "PATH_INTO_PACKED": ("proof rejected: " + ERR + "pathIntoPacked", 37),
    "PATH_INTO_GAP": ("proof rejected: " + ERR + "pathIntoGap", 38),
    "PATH_PAST_SPINE": ("proof rejected: " + ERR + "pathPastSpine", 39),
    "MERKLEIZE_LIMIT": ("chunks rejected: " + ERR + "merkleizeLimit {count} {limit}", 48),
}


def _bytes(text: str) -> bytes:
    return bytes.fromhex(text.removeprefix("0x"))


# The package refuses a field name on a basic value as a value with no parts.
# EthLib refuses it as a missing field, as it does every name outside a container.
NAME_ON_A_BASIC_VALUE = {("nested/slot/x", "NO_PARTS"): ("path: no field x", 0)}


def _expected(case: dict[str, JsonValue]) -> tuple[str, int]:
    """The whole message and the code of EthLib for the fault of a case."""
    fault = as_str(case, "fault")
    key = (_path_id(case), fault) if "path" in case else None
    if key in NAME_ON_A_BASIC_VALUE:
        return NAME_ON_A_BASIC_VALUE[key]
    template, code = FAULTS[fault]
    return template.format_map(case), code


def _climb(node: bytes, gindex: int, branch: list[bytes]) -> bytes:
    """The root that a node and its branch reach, by the bits of its generalized index."""
    for sibling in branch:
        pair = sibling + node if gindex & 1 else node + sibling
        node, gindex = hashlib.sha256(pair).digest(), gindex >> 1
    assert gindex == 1
    return node


def _type(name: str) -> str | dict[str, JsonValue]:
    """The type of the file with this name, in the tagged form of the bindings."""
    ssz_type = TYPES[name]
    return ssz_type if isinstance(ssz_type, str) else as_object(ssz_type)


# The stub types a value of the bindings as `dict[str, Any]`.
def _value(name: str) -> tuple[str | dict[str, JsonValue], dict[str, Any]]:
    """The type of a value, and the value that EthLib reads from its bytes in the file."""
    value = VALUES[name]
    ssz_type = _type(as_str(value, "type"))
    return ssz_type, ssz.deserialize(ssz_type, _bytes(as_str(value, "serialized")))


def _path(case: dict[str, JsonValue]) -> list[str | int]:
    """The steps of the path of a case: field names, positions and words such as `__len__`."""
    return [step if isinstance(step, str) else as_int(step) for step in as_list(case, "path")]


def _limit(case: dict[str, JsonValue]) -> int | None:
    """The limit of a chunk case, or None for none; a case without the key raises KeyError."""
    return None if case["limit"] is None else as_int(case, "limit")


def _path_id(case: dict[str, JsonValue]) -> str:
    return "/".join([as_str(case, "type"), *map(str, as_list(case, "path"))])


def _proof_id(pair: tuple[str, dict[str, JsonValue]]) -> str:
    return f"{pair[0]}/{pair[1]['gindex']}"


def _chunks_id(case: dict[str, JsonValue]) -> str:
    return f"{len(as_list(case, 'chunks'))}/{case['limit']}"


def test_digests() -> None:
    """Every file of the directory is pinned, and has its pinned digest."""
    lines = (FILES / "SHA256SUMS").read_text().splitlines()
    entries = [line.split("  ", 1) for line in lines if not line.startswith("#")]
    for digest, name in entries:
        assert hashlib.sha256((FILES / name).read_bytes()).hexdigest() == digest, name
    pinned = {name for _, name in entries} | {"SHA256SUMS", "README.md"}
    assert pinned == {path.name for path in FILES.iterdir()}


def test_counts() -> None:
    """The file holds 123 paths, 26 values with 900 indices, and 28 chunk lists."""
    assert (len(INDICES), len(REFUSED_PATHS)) == (77, 46)
    assert len(VALUES) == 26
    assert (len(PROOFS), len(REFUSED_PROOFS)) == (243, 657)
    assert (len(ROOTS), len(REFUSED_CHUNKS)) == (25, 3)


@pytest.mark.parametrize("name", VALUES)
def test_value_has_the_root_of_the_package(name: str) -> None:
    # The types and values of the file mean in EthLib what they mean in the package.
    ssz_type, value = _value(name)
    assert ssz.serialize(ssz_type, value) == _bytes(as_str(VALUES[name], "serialized"))
    assert ssz.hash_tree_root(ssz_type, value) == _bytes(as_str(VALUES[name], "root"))


@pytest.mark.parametrize(("name", "case"), PROOFS, ids=map(_proof_id, PROOFS))
def test_branch_of_the_package_reaches_its_root(name: str, case: dict[str, JsonValue]) -> None:
    # The package's leaf and branch hash up to the root it gives, so its proofs are sound.
    branch = [_bytes(as_str(node)) for node in as_list(case, "branch")]
    root = _bytes(as_str(VALUES[name], "root"))
    assert _climb(_bytes(as_str(case, "leaf")), as_int(case, "gindex"), branch) == root


@pytest.mark.parametrize("case", INDICES, ids=map(_path_id, INDICES))
def test_generalized_index(case: dict[str, JsonValue]) -> None:
    gindex = ssz.get_generalized_index(_type(as_str(case, "type")), *_path(case))
    assert gindex == as_int(case, "gindex")


@pytest.mark.parametrize("case", REFUSED_PATHS, ids=map(_path_id, REFUSED_PATHS))
def test_generalized_index_refuses(case: dict[str, JsonValue]) -> None:
    message, code = _expected(case)
    with raises(SszError, message) as caught:
        ssz.get_generalized_index(_type(as_str(case, "type")), *_path(case))
    assert caught.value.code == code


@pytest.mark.parametrize(("name", "case"), PROOFS, ids=map(_proof_id, PROOFS))
def test_merkle_proof(name: str, case: dict[str, JsonValue]) -> None:
    ssz_type, value = _value(name)
    branch = [_bytes(as_str(node)) for node in as_list(case, "branch")]
    assert ssz.compute_merkle_proof(ssz_type, value, as_int(case, "gindex")) == branch


@pytest.mark.parametrize(("name", "case"), REFUSED_PROOFS, ids=map(_proof_id, REFUSED_PROOFS))
def test_merkle_proof_refuses(name: str, case: dict[str, JsonValue]) -> None:
    ssz_type, value = _value(name)
    message, code = _expected(case)
    with raises(SszError, message) as caught:
        ssz.compute_merkle_proof(ssz_type, value, as_int(case, "gindex"))
    assert caught.value.code == code


@pytest.mark.parametrize("case", ROOTS, ids=map(_chunks_id, ROOTS))
def test_merkleize_chunks(case: dict[str, JsonValue]) -> None:
    chunks = [_bytes(as_str(chunk)) for chunk in as_list(case, "chunks")]
    assert ssz.merkleize_chunks(chunks, _limit(case)) == _bytes(as_str(case, "root"))


@pytest.mark.parametrize("case", REFUSED_CHUNKS, ids=map(_chunks_id, REFUSED_CHUNKS))
def test_merkleize_chunks_refuses(case: dict[str, JsonValue]) -> None:
    message, code = _expected(case)
    chunks = [_bytes(as_str(chunk)) for chunk in as_list(case, "chunks")]
    with raises(SszError, message) as caught:
        ssz.merkleize_chunks(chunks, _limit(case))
    assert caught.value.code == code
