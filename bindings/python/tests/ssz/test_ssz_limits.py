"""SSZ of lists whose limits reach 2^32 or 2^64 bytes or chunks, against ssz-specs v0.2.0."""

import hashlib
from pathlib import Path

import pytest

from ethlib import JsonValue
from ethlib.errors import SszError
from ethlib.serialization import ssz
from json_values import as_int, as_list, as_object, as_str, load
from raising import raises

FILES = Path(__file__).resolve().parents[4] / "tests" / "serialization" / "ssz_limits"
CASES = as_list(load(FILES / "cases.json"))
VALID = [c for c in CASES if as_object(c)["root"] is not None]
INVALID = [c for c in CASES if as_object(c)["root"] is None]


def _type(case: JsonValue) -> dict[str, object]:
    """The type of a case, in the tagged form of the bindings."""
    kind, limit = as_str(case, "kind"), as_int(case, "limit")
    if kind == "list":
        return {"list": [{"uint": as_int(case, "width")}, limit]}
    return {kind: limit}


def _value(case: JsonValue) -> dict[str, object]:
    """The value of a valid case, in the tagged form of the bindings."""
    kind, value = as_str(case, "kind"), as_list(case, "value")
    if kind == "list":
        return {"seq": [{"uint": as_int(n)} for n in value]}
    if kind == "byte_list":
        return {"bytes": "0x" + bytes(as_int(n) for n in value).hex()}
    return {"bits": value}


def _data(case: JsonValue) -> bytes:
    return bytes.fromhex(as_str(case, "serialized").removeprefix("0x"))


def test_digests() -> None:
    """Every file of the directory is pinned, and has its pinned digest."""
    lines = (FILES / "SHA256SUMS").read_text().splitlines()
    entries = [line.split("  ", 1) for line in lines if not line.startswith("#")]
    for digest, name in entries:
        assert hashlib.sha256((FILES / name).read_bytes()).hexdigest() == digest, name
    pinned = {name for _, name in entries} | {"SHA256SUMS", "README.md"}
    assert pinned == {path.name for path in FILES.iterdir()}


def test_counts() -> None:
    """The file holds 75 values and 36 rejected inputs, over 25 types."""
    assert (len(VALID), len(INVALID)) == (75, 36)
    assert len({as_str(c, "name").split("/")[0] for c in CASES}) == 25


@pytest.mark.parametrize("case", VALID, ids=[as_str(c, "name") for c in VALID])
def test_valid(case: JsonValue) -> None:
    kind, value, data = _type(case), _value(case), _data(case)
    assert ssz.serialize(kind, value) == data
    assert ssz.deserialize(kind, data) == value
    assert ssz.hash_tree_root(kind, value).hex() == as_str(case, "root").removeprefix("0x")


def _rejection(case: JsonValue) -> tuple[str, int]:
    """The message and the code with which the decoder rejects an invalid case."""
    reason = as_str(case, "reason")
    if reason == "partial_element":
        return f"scopeUndivided {len(_data(case))} {as_int(case, 'width')}", 5
    return {"empty": ("emptyEncoding", 16), "no_delimiter": ("trailingZeros", 18)}[reason]


@pytest.mark.parametrize("case", INVALID, ids=[as_str(c, "name") for c in INVALID])
def test_invalid(case: JsonValue) -> None:
    error, code = _rejection(case)
    with raises(SszError, f"input rejected: EthLib.Serialization.Ssz.Err.{error}") as caught:
        ssz.deserialize(_type(case), _data(case))
    assert caught.value.code == code
