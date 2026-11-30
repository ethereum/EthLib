"""SSZ against the test vectors of the ssz-specs release v0.1.0."""

import hashlib
import re
from collections.abc import Callable, Iterable, Mapping, Sequence
from pathlib import Path
from typing import NamedTuple, TypeAlias

import pytest

from ethlib import JsonValue
from ethlib.errors import SszError
from ethlib.serialization import ssz
from json_values import as_int, as_list, as_object, as_str, parse
from raising import raises

FILES = Path(__file__).resolve().parents[4] / "tests" / "serialization" / "ssz"

# The cases of each fixture directory, as the release counts them.
COUNTS = {
    "test_basic_types": 59,
    "test_compatible_unions": 16,
    "test_decode_failure_smoke": 1,
    "test_merkleization_boundaries": 8,
    "test_progressive_containers": 15,
    "test_progressive_types": 18,
}

BOOL = "bool"
UINT8, UINT16, UINT32, UINT64 = ({"uint": n} for n in (1, 2, 4, 8))
BYTES32 = {"byte_vector": 32}


# A type in the tagged form of the bindings: a name such as `bool`, or one kind and its parameters.
SszType: TypeAlias = str | Mapping[str, object]


def _progressive_container(
    active: Iterable[int], fields: Iterable[Sequence[object]]
) -> dict[str, object]:
    """A progressive container: its layout bits, then its fields in order."""
    layout = [bool(bit) for bit in active]
    return {"progressive_container": [layout, [list(field) for field in fields]]}


def _progressive_list(element: SszType) -> dict[str, object]:
    """A progressive list, with no limit."""
    return {"progressive_list": [element, None]}


# The types of the release, written out from the filler classes of its source tree.
# A name can mean another type in another directory, so each directory has its own table.
BASIC = {
    "Boolean": BOOL,
    "Uint8": UINT8,
    "Uint16": UINT16,
    "Uint32": UINT32,
    "Uint64": UINT64,
    "Uint128": {"uint": 16},
    "Uint256": {"uint": 32},
    "Bytes4": {"byte_vector": 4},
    "Bytes32": BYTES32,
    "Bytes52": {"byte_vector": 52},
    "Bytes64": {"byte_vector": 64},
    "ByteList512KiB": {"byte_list": 512 * 1024},
    "SampleBitVector8": {"bitvector": 8},
    "SampleBitVector64": {"bitvector": 64},
    "SampleBitList16": {"bitlist": 16},
    "SampleUint16Vector3": {"vector": [UINT16, 3]},
    "SampleUint64Vector4": {"vector": [UINT64, 4]},
    "SampleUint32List16": {"list": [UINT32, 16]},
    "SampleBytes32List8": {"list": [BYTES32, 8]},
}

UNION_SQUARE = _progressive_container([1, 0, 1], [("side", UINT16), ("color", UINT8)])
UNION_CIRCLE = _progressive_container([0, 1, 1], [("radius", UINT16), ("color", UINT8)])
UNION_LIST4 = {"list": [UINT16, 4]}
UNION_SHAPE = {"compatible_union": [[1, UNION_SQUARE], [2, UNION_CIRCLE], [127, UNION_SQUARE]]}
UNIONS = {
    "SampleShape": UNION_SHAPE,
    "SampleNumbers": {"compatible_union": [[1, UNION_LIST4], [2, UNION_LIST4]]},
    "SampleEmptyProne": {
        "compatible_union": [
            [1, _progressive_list(UNION_SQUARE)],
            [2, _progressive_list(UNION_CIRCLE)],
        ]
    },
    "SampleNestedShape": {
        "compatible_union": [
            [1, UNION_SHAPE],
            [2, {"compatible_union": [[5, UNION_SQUARE]]}],
        ]
    },
    "SampleShapeContainer": {"container": [["tag", UINT64], ["body", UNION_SHAPE]]},
    "SampleShapeProgressiveContainer": _progressive_container(
        [1, 0, 1], [("tag", UINT64), ("body", UNION_SHAPE)]
    ),
    "SampleShapeProgressiveList": _progressive_list(UNION_SHAPE),
}

SMOKE = {"SmokeBitList8": {"bitlist": 8}}

BOUNDARIES = {
    **{f"BoundaryBitVector{n}": {"bitvector": n} for n in (1, 7, 9, 255, 256, 257)},
    "BoundaryBitList256": {"bitlist": 256},
    "BoundaryUint64List32": {"list": [UINT64, 32]},
}

SQUARE = _progressive_container([1, 0, 1], [("side", UINT16), ("color", UINT8)])
CONTAINERS = {
    "SampleSquare": SQUARE,
    "SampleCircle": _progressive_container([0, 1, 1], [("radius", UINT16), ("color", UINT8)]),
    "SampleOneField": _progressive_container([1], [("a", UINT16)]),
    "SampleLeadingGaps": _progressive_container([0, 0, 1], [("c", UINT32)]),
    "SampleMultipleGaps": _progressive_container(
        [1, 0, 0, 1, 0, 1], [("a", UINT8), ("b", UINT16), ("c", UINT32)]
    ),
    "SampleWidestLayout": _progressive_container([0] * 255 + [1], [("tail", UINT8)]),
    "SampleLevelBoundary": _progressive_container(
        [1] + [0] * 20 + [1], [("first", UINT16), ("last", UINT8)]
    ),
    "SampleBoundedListField": _progressive_container(
        [1, 0, 1], [("head", UINT64), ("body", {"list": [UINT16, 4]})]
    ),
    "SampleProgressiveFields": _progressive_container(
        [1, 1, 1],
        [
            ("head", UINT64),
            ("numbers", _progressive_list(UINT64)),
            ("flags", {"progressive_bitlist": None}),
        ],
    ),
    "SampleOuterShape": _progressive_container(
        [1, 0, 1],
        [
            ("head", UINT8),
            ("inner", _progressive_container([1, 0, 1], [("x", UINT16), ("y", UINT8)])),
        ],
    ),
    "SampleSquareProgressiveList": _progressive_list(SQUARE),
    "SampleShapeContainer": {"container": [["tag", UINT8], ["shape", SQUARE]]},
}

PROGRESSIVE = {
    "ProgressiveBitList": {"progressive_bitlist": None},
    "SampleUint64ProgressiveList": _progressive_list(UINT64),
    "SampleBytes32ProgressiveList": _progressive_list(BYTES32),
    "SampleNestedProgressiveList": _progressive_list(_progressive_list(UINT16)),
    "SampleContainerWithProgressiveList": {
        "container": [
            ["a", UINT16],
            ["b", _progressive_list(UINT64)],
            ["c", UINT8],
        ]
    },
}

TYPES = {
    "test_basic_types": BASIC,
    "test_compatible_unions": UNIONS,
    "test_decode_failure_smoke": SMOKE,
    "test_merkleization_boundaries": BOUNDARIES,
    "test_progressive_containers": CONTAINERS,
    "test_progressive_types": PROGRESSIVE,
}


def _scope(compare: Callable[[int, int], bool]) -> Callable[[str], bool]:
    """Whether a Lean error is a byte budget, other than the width, that passes `compare`."""

    def check(fault: str) -> bool:
        match = re.fullmatch(r"scope (\d+) (\d+)", fault)
        return match is not None and compare(int(match.group(2)), int(match.group(1)))

    return check


_short = _scope(lambda budget, width: budget < width)

# Whether a Lean error names each rejection reason of the release.
# The release says SCOPE for bytes past a fixed width, and TRUNCATED for bytes short of it.
# EthLib names both a budget that is not the width, with the width and the budget.
REJECTION = {
    "FIRST_OFFSET": lambda fault: re.fullmatch(r"firstOffset \d+ \d+", fault) is not None,
    "LIMIT": lambda fault: re.fullmatch(r"overLimit \d+ \d+", fault) is not None,
    "NO_SELECTOR": lambda fault: fault == "noSelector",
    "SCOPE": _scope(lambda budget, width: budget > width),
    "TRUNCATED": lambda fault: (
        re.fullmatch(r"truncated \d+ \d+", fault) is not None or _short(fault)
    ),
    "UNKNOWN_SELECTOR": lambda fault: re.fullmatch(r"unknownSelector \d+", fault) is not None,
}


def _ssz_type(value: object) -> SszType:
    """A type of the tables above; any other value raises TypeError."""
    if isinstance(value, str):
        return value
    if not isinstance(value, dict):
        raise TypeError(f"expected a type, got {value!r}")
    members: dict[str, object] = {}
    for kind, body in value.items():
        if not isinstance(kind, str):
            raise TypeError(f"expected the name of a kind of type, got {kind!r}")
        members[kind] = body
    return members


def _part(body: object, index: int) -> object:
    """A parameter of a type, which the tables write as a list; any other body raises TypeError."""
    if not isinstance(body, list):
        raise TypeError(f"expected the parameters of a type, got {body!r}")
    return body[index]


def _fields(body: object) -> list[tuple[str, SszType]]:
    """The fields of a container, each a name and a type; any other body raises TypeError."""
    if not isinstance(body, list):
        raise TypeError(f"expected the fields of a container, got {body!r}")
    fields: list[tuple[str, SszType]] = []
    for name, field in body:
        if not isinstance(name, str):
            raise TypeError(f"expected the name of a field, got {name!r}")
        fields.append((name, _ssz_type(field)))
    return fields


def _options(body: object) -> dict[int, SszType]:
    """The options of a union, each a type by its selector; any other body raises TypeError."""
    if not isinstance(body, list):
        raise TypeError(f"expected the options of a union, got {body!r}")
    options: dict[int, SszType] = {}
    for selector, option in body:
        if not isinstance(selector, int):
            raise TypeError(f"expected a selector, got {selector!r}")
        options[selector] = _ssz_type(option)
    return options


def _uint(value: JsonValue) -> int:
    """An unsigned integer that a fixture writes as a number or a decimal string."""
    if isinstance(value, (int, str)):
        return int(value)
    raise TypeError(f"expected an integer, got {value!r}")


def _tagged(ssz_type: SszType, value: JsonValue) -> dict[str, object]:
    """The tagged form that the binding takes of a value that a fixture writes."""
    if ssz_type == BOOL:
        return {"bool": value}
    if isinstance(ssz_type, str):
        raise AssertionError(f"no reader for the type {ssz_type}")
    ((kind, body),) = ssz_type.items()
    if kind == "uint":
        return {"uint": _uint(value)}
    if kind == "byte_vector":
        return {"bytes": value}
    if kind == "byte_list":
        return {"bytes": as_object(value)["data"]}
    if kind in ("bitvector", "bitlist", "progressive_bitlist"):
        return {"bits": as_object(value)["data"]}
    if kind in ("vector", "list", "progressive_list"):
        element = _ssz_type(_part(body, 0))
        return {"seq": [_tagged(element, item) for item in as_list(value, "data")]}
    if kind == "container":
        return {"seq": [_tagged(field, as_object(value)[name]) for name, field in _fields(body)]}
    if kind == "progressive_container":
        fields = _fields(_part(body, 1))
        return {"seq": [_tagged(field, as_object(value)[name]) for name, field in fields]}
    if kind == "compatible_union":
        selector = as_int(value, "selector")
        option = _options(body)[selector]
        return {"union": [selector, _tagged(option, as_object(value)["data"])]}
    raise AssertionError(f"no reader for the type {kind}")


class SpecCase(NamedTuple):
    """A case of the release: its directory, its file name and its fixture."""

    directory: str
    name: str
    fixture: dict[str, JsonValue]


def _cases() -> list[SpecCase]:
    """Each case of the release, in the order of its files."""
    cases: list[SpecCase] = []
    for path in sorted(FILES.glob("*/*.json")):
        (fixture,) = as_object(parse(path.read_text(encoding="utf-8"))).values()
        cases.append(SpecCase(path.parent.name, path.stem, as_object(fixture)))
    return cases


CASES = _cases()


def _accepted() -> list[pytest.ParameterSet]:
    return [
        pytest.param(case.directory, case.fixture, id=case.name)
        for case in CASES
        if "rejectionReason" not in case.fixture
    ]


# The Lean error that each rejected case of the release meets, by its file name.
FAULTS = {
    "test_compatible_union_decode_failure_empty_input": "noSelector",
    "test_compatible_union_decode_failure_reserved_zero_selector": "unknownSelector 0",
    "test_compatible_union_decode_failure_trailing_byte": "scope 3 4",
    "test_compatible_union_decode_failure_truncated_payload": "scope 3 1",
    "test_compatible_union_decode_failure_undeclared_selector": "unknownSelector 3",
    "test_progressive_container_decode_failure_first_offset": "firstOffset 12 13",
    "test_progressive_container_decode_failure_trailing_byte": "scope 3 4",
    "test_ssz_decode_failure_bitlist_exceeds_limit": "overLimit 8 12",
}


def _rejected() -> list[pytest.ParameterSet]:
    return [
        pytest.param(case.directory, case.fixture, FAULTS[case.name], id=case.name)
        for case in CASES
        if "rejectionReason" in case.fixture
    ]


def test_digests():
    lines = (FILES / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
    entries = [line.split() for line in lines if not line.startswith("#")]
    assert len(entries) == sum(1 for _ in FILES.rglob("*.json"))
    for digest, name in entries:
        assert hashlib.sha256((FILES / name).read_bytes()).hexdigest() == digest, name


def test_counts() -> None:
    found: dict[str, int] = {}
    for case in CASES:
        found[case.directory] = found.get(case.directory, 0) + 1
    assert found == COUNTS


@pytest.mark.parametrize(("directory", "fixture"), _accepted())
def test_accepted(directory: str, fixture: dict[str, JsonValue]) -> None:
    ssz_type = TYPES[directory][as_str(fixture, "typeName")]
    value = _tagged(ssz_type, fixture["value"])
    encoded = bytes.fromhex(as_str(fixture, "serialized").removeprefix("0x"))
    assert ssz.serialize(ssz_type, value) == encoded
    assert ssz.deserialize(ssz_type, encoded) == value
    assert ssz.hash_tree_root(ssz_type, value).hex() == as_str(fixture, "root").removeprefix("0x")


@pytest.mark.parametrize(("directory", "fixture", "fault"), _rejected())
def test_rejected(directory: str, fixture: dict[str, JsonValue], fault: str) -> None:
    ssz_type = TYPES[directory][as_str(fixture, "typeName")]
    data = bytes.fromhex(as_str(fixture, "rawBytes").removeprefix("0x"))
    with raises(SszError, "input rejected: EthLib.Serialization.Ssz.Err." + fault):
        ssz.deserialize(ssz_type, data)
    assert REJECTION[as_str(fixture, "rejectionReason")](fault), fault
