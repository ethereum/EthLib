"""Read a JSON value in the shape that a test expects, or raise TypeError."""

import json
import math
from pathlib import Path
from typing import NoReturn

from ethlib import JsonValue


def typed(value: object) -> JsonValue:
    """A value that a loader gave, rebuilt so that the checker knows its JSON type."""
    if isinstance(value, float) and not math.isfinite(value):
        raise TypeError(f"expected a finite JSON number, got {value!r}")
    if value is None or isinstance(value, (bool, int, float, str)):
        return value
    if isinstance(value, list):
        return [typed(item) for item in value]
    if isinstance(value, dict):
        members: dict[str, JsonValue] = {}
        for key, member in value.items():
            if not isinstance(key, str):
                raise TypeError(f"expected a JSON key, got {key!r}")
            members[key] = typed(member)
        return members
    raise TypeError(f"expected a JSON value, got {value!r}")


def _constant(name: str) -> NoReturn:
    """Reject the constants NaN, Infinity and -Infinity, which JSON does not have."""
    raise TypeError(f"expected a JSON value, got the constant {name}")


def _members(pairs: list[tuple[str, object]]) -> dict[str, object]:
    """The members of an object, which must not repeat a key."""
    members: dict[str, object] = {}
    for key, member in pairs:
        if key in members:
            raise TypeError(f"expected distinct keys in a JSON object, got {key!r} twice")
        members[key] = member
    return members


def parse(text: str) -> JsonValue:
    """The JSON value that a text holds."""
    return typed(json.loads(text, parse_constant=_constant, object_pairs_hook=_members))


def load(path: Path) -> JsonValue:
    """The JSON value that a file holds."""
    return parse(path.read_text(encoding="utf-8"))


def _step(value: JsonValue, step: str | int) -> JsonValue:
    """The member of an object at a key, or the item of an array at an index from 0."""
    # A bool is an int in Python, but no step of a path.
    if isinstance(step, bool):
        raise TypeError(f"expected a key or an index, got {step!r}")
    if isinstance(step, str):
        members = as_object(value)
        if step not in members:
            raise TypeError(f"expected a JSON object with the key {step!r}, got {sorted(members)}")
        return members[step]
    items = as_list(value)
    if not 0 <= step < len(items):
        raise TypeError(f"expected a JSON array with the index {step}, got {len(items)} items")
    return items[step]


def _at(value: JsonValue, path: tuple[str | int, ...]) -> JsonValue:
    """The value at the path, each step a key of an object or an index of an array."""
    for step in path:
        value = _step(value, step)
    return value


def as_object(value: JsonValue, *path: str | int) -> dict[str, JsonValue]:
    """The object at the path inside the value, not a copy."""
    found = _at(value, path)
    if not isinstance(found, dict):
        raise TypeError(f"expected a JSON object, got {found!r}")
    return found


def as_list(value: JsonValue, *path: str | int) -> list[JsonValue]:
    """The array at the path inside the value, not a copy."""
    found = _at(value, path)
    if not isinstance(found, list):
        raise TypeError(f"expected a JSON array, got {found!r}")
    return found


def as_str(value: JsonValue, *path: str | int) -> str:
    """The string at the path inside the value."""
    found = _at(value, path)
    if not isinstance(found, str):
        raise TypeError(f"expected a JSON string, got {found!r}")
    return found


def as_optional_str(value: JsonValue, *path: str | int) -> str | None:
    """The string at the path inside the value, or None for a null there."""
    found = _at(value, path)
    if found is not None and not isinstance(found, str):
        raise TypeError(f"expected a JSON string or null, got {found!r}")
    return found


def as_int(value: JsonValue, *path: str | int) -> int:
    """The integer at the path inside the value; a bool is no integer."""
    found = _at(value, path)
    if isinstance(found, bool) or not isinstance(found, int):
        raise TypeError(f"expected a JSON integer, got {found!r}")
    return found


def as_bool(value: JsonValue, *path: str | int) -> bool:
    """The boolean at the path inside the value."""
    found = _at(value, path)
    if not isinstance(found, bool):
        raise TypeError(f"expected a JSON boolean, got {found!r}")
    return found
