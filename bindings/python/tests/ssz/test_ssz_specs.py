"""SSZ against the six vector formats of the ssz-specs release v0.2.0."""

import hashlib
import re
from collections.abc import Callable
from pathlib import Path
from typing import Any, NamedTuple, TypeAlias

import pytest

from ethlib import JsonValue
from ethlib.errors import SszError
from ethlib.serialization import ssz
from json_values import as_int, as_list, as_object, as_str, load
from raising import raises

ROOT = Path(__file__).resolve().parents[4] / "tests" / "serialization" / "ssz"
FILES = ROOT / "fixtures"

# Each rejection reason of the release, and the constructor of the Lean error that carries it.
# The release README lists the reasons; `Err.reason` in EthLib gives the same names.
CONSTRUCTOR = {
    "BITFIELD_DELIMITER": "bitfieldDelimiter",
    "BITFIELD_PADDING": "bitfieldPadding",
    "BITFIELD_TRAILING_ZEROS": "bitfieldTrailingZeros",
    "BRANCH_LENGTH": "branchLength",
    "CONTAINER_EMPTY": "containerEmpty",
    "COUNT": "count",
    "ELEMENT_KIND": "elementKind",
    "EMPTY_ENCODING": "emptyEncoding",
    "EMPTY_REQUEST": "emptyRequest",
    "FIRST_OFFSET": "firstOffset",
    "HEX_DIGITS": "hexDigits",
    "HEX_LENGTH": "hexLength",
    "HEX_PREFIX": "hexPrefix",
    "LAYOUT_FIELD_COUNT": "layoutFieldCount",
    "LAYOUT_TOO_WIDE": "layoutTooWide",
    "LAYOUT_TRAILING_GAP": "layoutTrailingGap",
    "LAYOUT_WIDTH": "layoutWidth",
    "LEAF_COUNT": "leafCount",
    "LIMIT": "overLimit",
    "MISSING_FIELD": "missingField",
    "NESTED_INDEX": "nestedIndex",
    "NO_DEFAULT": "noDefault",
    "NO_DELIMITER": "noDelimiter",
    "NO_MIXIN": "noMixin",
    "NO_PARTS": "noParts",
    "NO_PARTS_MIXIN": "noPartsMixin",
    "NO_SELECTOR": "noSelector",
    "NO_SUCH_FIELD": "noSuchField",
    "NO_SUCH_OPTION": "noSuchOption",
    "NO_SUCH_POSITION": "noSuchPosition",
    "NOT_A_BIT": "notABit",
    "NOT_A_POSITION": "notAPosition",
    "OFFSET_BELOW_TABLE": "offsetBelowTable",
    "OFFSET_PAST_SCOPE": "offsetPastScope",
    "OFFSET_UNALIGNED": "offsetUnaligned",
    "OFFSET_UNORDERED": "offsetUnordered",
    "OVER_LIMIT": "documentOverLimit",
    "PADDING_BITS": "paddingBits",
    "PATH_INTO_GAP": "pathIntoGap",
    "PATH_PAST_SPINE": "pathPastSpine",
    "PROOF_LENGTH": "proofLength",
    "REPEATED_INDEX": "repeatedIndex",
    "ROOT_HAS_NO_BRANCH": "rootHasNoBranch",
    "SCOPE": "scope",
    "SCOPE_TOO_SMALL": "scopeTooSmall",
    "SCOPE_UNDIVIDED": "scopeUndivided",
    "STRUCT_NOT_AN_OBJECT": "structNotAnObject",
    "TRAILING_ZEROS": "trailingZeros",
    "UINT_RANGE": "uintRange",
    "UINT_WIDTH": "uintWidth",
    "UNDECLARED_FIELD": "undeclaredField",
    "UNDECLARED_SELECTOR": "undeclaredSelector",
    "UNION_EMPTY": "unionEmpty",
    "UNION_INCOMPATIBLE": "unionIncompatible",
    "UNION_SELECTOR_RANGE": "unionSelectorRange",
    "UNKNOWN_SELECTOR": "unknownSelector",
    "VECTOR_EMPTY": "vectorEmpty",
}

# The words of a path that name a mixed-in node, in the two spellings of the release.
WORDS = {
    "elementCount": "__len__",
    "fieldLayout": "__active_fields__",
    "typeSelector": "__selector__",
    "__len__": "__len__",
    "__active_fields__": "__active_fields__",
    "__selector__": "__selector__",
}


# A type in the tagged form of the bindings: a name such as `bool`, or one kind and its parameters.
SszType: TypeAlias = str | dict[str, object]


class DescriptorError(Exception):
    """A type descriptor that breaks a rule of the descriptor format, with the reason it names."""

    def __init__(self, reason: str) -> None:
        super().__init__(reason)
        self.reason = reason


# The keys that each kind of descriptor carries beside its kind, and those it may leave out.
KEYS = {
    "Boolean": ((), ()),
    "Byte": (("bits",), ()),
    "BitVector": (("length",), ()),
    "BitList": (("limit",), ()),
    "ProgressiveBitList": (("limit",), ("limit",)),
    "ByteVector": (("length",), ()),
    "ByteList": (("limit",), ()),
    "Vector": (("length", "elementType"), ()),
    "List": (("limit", "elementType"), ()),
    "ProgressiveList": (("limit", "elementType"), ("limit",)),
    "Container": (("fields",), ()),
    "ProgressiveContainer": (("activeFields", "fields"), ()),
    "CompatibleUnion": (("options",), ()),
}


def _count(value: JsonValue) -> int:
    """A count that a descriptor states: a whole number, refused when negative."""
    if not isinstance(value, int) or isinstance(value, bool):
        raise DescriptorError("BAD_DECLARATION")
    if value < 0:
        raise DescriptorError("CAPACITY_NEGATIVE")
    return value


def _layout_bit(value: JsonValue) -> bool:
    """One position of the layout of a progressive container: a gap or a field."""
    if value in (0, 1) and not isinstance(value, bool):
        return value == 1
    if isinstance(value, bool):
        return value
    raise DescriptorError("LAYOUT_NOT_BITS")


def _parts(
    descriptor: dict[str, JsonValue], key: str, label: str
) -> list[tuple[JsonValue, SszType]]:
    """The labelled parts of a struct or a union, each with the tagged type of its declaration."""
    parts = descriptor[key]
    if not isinstance(parts, list):
        raise DescriptorError("BAD_DECLARATION")
    out: list[tuple[JsonValue, SszType]] = []
    for part in parts:
        part = as_object(part)
        if label not in part or "type" not in part:
            raise DescriptorError("UNDECLARED")
        out.append((part[label], tagged_type(part["type"])))
    return out


def tagged_type(value: JsonValue) -> SszType:
    """The type in the tagged form of the bindings that a descriptor of the release declares."""
    descriptor = as_object(value)
    kind = descriptor.get("kind")
    if kind is None:
        raise DescriptorError("UNDECLARED")
    if not isinstance(kind, str):
        raise DescriptorError("BAD_DECLARATION")
    uint = re.fullmatch(r"Uint([0-9]+)", kind)
    keys, optional = (("bits",), ()) if uint else KEYS.get(kind, ((), ()))
    if not uint and kind not in KEYS:
        raise DescriptorError("BAD_DECLARATION")
    for key in descriptor:
        if key != "kind" and key not in keys:
            raise DescriptorError("NOT_ENTITLED")
    for key in keys:
        if key not in descriptor and key not in optional:
            raise DescriptorError("UNDECLARED")

    def bound() -> int | None:
        return _count(descriptor["limit"]) if "limit" in descriptor else None

    if uint:
        bits = _count(descriptor["bits"])
        # The bindings count a width in bytes, so a width of no whole number of bytes stops here.
        if bits % 8 != 0:
            raise DescriptorError("UINT_WIDTH")
        return {"uint": bits // 8}
    match kind:
        case "Boolean":
            return "bool"
        case "Byte":
            return {"byte": None}
        case "BitVector":
            return {"bitvector": _count(descriptor["length"])}
        case "BitList":
            return {"bitlist": _count(descriptor["limit"])}
        case "ProgressiveBitList":
            return {"progressive_bitlist": bound()}
        case "ByteVector":
            return {"byte_vector": _count(descriptor["length"])}
        case "ByteList":
            return {"byte_list": _count(descriptor["limit"])}
        case "Vector":
            element = tagged_type(descriptor["elementType"])
            return {"vector": [element, _count(descriptor["length"])]}
        case "List":
            element = tagged_type(descriptor["elementType"])
            return {"list": [element, _count(descriptor["limit"])]}
        case "ProgressiveList":
            return {"progressive_list": [tagged_type(descriptor["elementType"]), bound()]}
        case "Container":
            fields = [[as_str(name), t] for name, t in _parts(descriptor, "fields", "name")]
            return {"container": fields}
        case "ProgressiveContainer":
            layout = descriptor["activeFields"]
            if not isinstance(layout, list):
                raise DescriptorError("LAYOUT_NOT_BITS")
            active = [_layout_bit(bit) for bit in layout]
            fields = [[as_str(name), t] for name, t in _parts(descriptor, "fields", "name")]
            return {"progressive_container": [active, fields]}
        case _:
            options = [[_count(sel), t] for sel, t in _parts(descriptor, "options", "selector")]
            return {"compatible_union": options}


def _valid(fixture: dict[str, JsonValue]) -> bool:
    """The verdict of a vector, always present."""
    valid = fixture["valid"]
    assert isinstance(valid, bool), valid
    return valid


def _hex(value: JsonValue) -> bytes:
    return bytes.fromhex(as_str(value).removeprefix("0x"))


def _refused(call: Callable[[], object], context: str, reason: str) -> None:
    """Expect an SSZ error with the context and the constructor of the reason, and any arguments."""
    with pytest.raises(SszError) as error:
        call()
    pattern = rf"{re.escape(context)}: EthLib\.Serialization\.Ssz\.Err\.{CONSTRUCTOR[reason]}( .+)?"
    assert re.fullmatch(pattern, str(error.value)), str(error.value)


def _index_step(step: JsonValue) -> int | str:
    """A step of a generalized-index path: a field name, a position, or a word as an object."""
    if isinstance(step, dict):
        return WORDS[as_str(step, "mixin")]
    if isinstance(step, (int, str)) and not isinstance(step, bool):
        return step
    raise TypeError(f"expected a path step, got {step!r}")


def _proof_step(step: JsonValue) -> int | str:
    """A step of a proof path: an object with a field, a position, or a word."""
    (kind, value), *rest = as_object(step).items()
    assert not rest, step
    if kind == "mixin":
        return WORDS[as_str(value)]
    if kind == "field":
        return as_str(value)
    return as_int(step, "position")


class Case(NamedTuple):
    """A vector of the release: its format, its path under the fixtures, and its fields."""

    format: str
    name: str
    fixture: dict[str, JsonValue]


def _cases() -> list[Case]:
    cases: list[Case] = []
    for path in sorted(FILES.glob("*/*/*/*.json")):
        name = str(path.relative_to(FILES))
        cases.append(Case(path.relative_to(FILES).parts[0], name, as_object(load(path))))
    return cases


CASES = _cases()


def _of(fmt: str) -> list[pytest.ParameterSet]:
    return [pytest.param(c.fixture, id=c.name) for c in CASES if c.format == fmt]


def _value(t: SszType, fixture: dict[str, JsonValue]) -> dict[str, Any]:
    """The value of a vector, which the release writes under the JSON mapping."""
    return ssz.value_of_json(t, fixture["value"])


def test_digests() -> None:
    lines = (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
    entries = [line.split() for line in lines if not line.startswith("#")]
    assert len(entries) == sum(1 for p in FILES.rglob("*") if p.is_file())
    for digest, name in entries:
        assert hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == digest, name


def test_index_and_count() -> None:
    """Each case of the index is a file with its digest, and the manifest counts them."""
    index = as_list(load(FILES / "index.json"), "cases")
    assert len(index) == as_int(load(FILES / "manifest.json"), "caseCount") == len(CASES)
    for entry in index:
        path = FILES / as_str(entry, "path").removeprefix("fixtures/")
        assert hashlib.sha256(path.read_bytes()).hexdigest() == as_str(entry, "sha256"), path


@pytest.mark.parametrize("fixture", _of("ssz"))
def test_ssz(fixture: dict[str, JsonValue]) -> None:
    t = tagged_type(fixture["typeDescriptor"])
    data = _hex(fixture["serialized"])
    if not _valid(fixture):
        _refused(
            lambda: ssz.deserialize(t, data), "input rejected", as_str(fixture, "rejectionReason")
        )
        return
    value = _value(t, fixture)
    assert ssz.serialize(t, value) == data
    assert ssz.deserialize(t, data) == value
    assert ssz.hash_tree_root(t, value) == _hex(fixture["root"])


@pytest.mark.parametrize("fixture", _of("ssz_type_rejection"))
def test_type_rejection(fixture: dict[str, JsonValue]) -> None:
    reason = as_str(fixture, "rejectionReason")
    try:
        t = tagged_type(fixture["typeDescriptor"])
    except DescriptorError as fault:
        # A rule of the descriptor format: the tagged form of the bindings cannot spell such a type.
        assert fault.reason == reason
        return
    _refused(lambda: ssz.deserialize(t, b""), "type rejected", reason)


@pytest.mark.parametrize("fixture", _of("ssz_gindex"))
def test_gindex(fixture: dict[str, JsonValue]) -> None:
    t = tagged_type(fixture["typeDescriptor"])
    steps = [_index_step(step) for step in as_list(fixture, "path")]
    if not _valid(fixture):
        if any(isinstance(step, int) and step < 0 for step in steps):
            # The bindings refuse a negative int before Lean reads it, so no reason names it.
            with raises(ValueError, "cannot pass a negative int to Lean"):
                ssz.get_generalized_index(t, *steps)
            return
        reason = as_str(fixture, "rejectionReason")
        _refused(lambda: ssz.get_generalized_index(t, *steps), "path rejected", reason)
        return
    # No binding gives the leaf count of a type, so `chunkCount` and `treeWidth` are not checked.
    index = ssz.get_generalized_index(t, *steps)
    assert index == int(as_str(fixture, "gindex"))
    assert index.bit_length() - 1 == as_int(fixture, "depth")


@pytest.mark.parametrize("fixture", _of("proof"))
def test_proof(fixture: dict[str, JsonValue]) -> None:
    t = tagged_type(fixture["typeDescriptor"])
    value = _value(t, fixture)
    root = _hex(fixture["root"])
    assert ssz.serialize(t, value) == _hex(fixture["serialized"])
    assert ssz.hash_tree_root(t, value) == root
    index = int(as_str(fixture, "index"))
    steps = [_proof_step(step) for step in as_list(fixture, "path")]
    assert ssz.get_generalized_index(t, *steps) == index
    reason = fixture.get("rejectionReason")
    if "leaf" not in fixture:
        # The tree of the value holds no node at the index, so no branch exists.
        _refused(lambda: ssz.compute_merkle_proof(t, value, index), "proof rejected", str(reason))
        return
    leaf = _hex(fixture["leaf"])
    branch = [_hex(node) for node in as_list(fixture, "branch")]
    if reason is not None:
        call = lambda: ssz.verify_merkle_proof(leaf, branch, index, root)  # noqa: E731
        _refused(call, "proof rejected", str(reason))
        return
    # The branch fixes its indices, so `branchIndices` is not checked apart.
    if _valid(fixture):
        assert ssz.compute_merkle_proof(t, value, index) == branch
    assert ssz.verify_merkle_proof(leaf, branch, index, root) is _valid(fixture)


@pytest.mark.parametrize("fixture", _of("multiproof"))
def test_multiproof(fixture: dict[str, JsonValue]) -> None:
    t = tagged_type(fixture["typeDescriptor"])
    value = _value(t, fixture)
    root = _hex(fixture["root"])
    assert ssz.serialize(t, value) == _hex(fixture["serialized"])
    assert ssz.hash_tree_root(t, value) == root
    indices = [int(as_str(i)) for i in as_list(fixture, "indices")]
    paths = [[_proof_step(step) for step in as_list(path)] for path in as_list(fixture, "paths")]
    assert [ssz.get_generalized_index(t, *path) for path in paths] == indices
    leaves = [_hex(node) for node in as_list(fixture, "leaves")]
    proof = [_hex(node) for node in as_list(fixture, "proof")]
    reason = fixture.get("rejectionReason")
    if reason is not None:
        call = lambda: ssz.verify_merkle_multiproof(leaves, proof, indices, root)  # noqa: E731
        _refused(call, "proof rejected", str(reason))
        return
    # No binding gives the helper indices; the nodes come in their order, so the proof pins it.
    if _valid(fixture):
        assert ssz.compute_merkle_multiproof(t, value, indices) == proof
    assert ssz.verify_merkle_multiproof(leaves, proof, indices, root) is _valid(fixture)


@pytest.mark.parametrize("fixture", _of("ssz_json"))
def test_json(fixture: dict[str, JsonValue]) -> None:
    t = tagged_type(fixture["typeDescriptor"])
    document = fixture["document"]
    if not _valid(fixture):
        reason = as_str(fixture, "rejectionReason")
        _refused(lambda: ssz.value_of_json(t, document), "document rejected", reason)
        return
    value = ssz.value_of_json(t, document)
    assert ssz.json_of_value(t, value) == document
    assert ssz.serialize(t, value) == _hex(fixture["serialized"])


def test_every_format_runs() -> None:
    """The six formats of the release each hold cases, so no format is skipped by its name."""
    formats = {case.format for case in CASES}
    assert formats == {"ssz", "ssz_type_rejection", "ssz_gindex", "proof", "multiproof", "ssz_json"}
