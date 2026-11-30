"""Read a YAML document as a JSON value, or raise TypeError."""

from pathlib import Path

from ruamel.yaml import YAML
from ruamel.yaml.constructor import DuplicateKeyError

from ethlib import JsonValue
from json_values import typed

# The safe loader builds plain mappings, sequences and scalars, which json_values checks.
_LOADER = YAML(typ="safe", pure=True)


def parse(text: str) -> JsonValue:
    """The JSON value that a YAML text holds."""
    try:
        value = _LOADER.load(text)
    except DuplicateKeyError as error:
        # The loader refuses a mapping that repeats a key, as json_values refuses such an object.
        raise TypeError(f"expected distinct keys in a YAML mapping, {error.problem}") from error
    return typed(value)


def load(path: Path) -> JsonValue:
    """The JSON value that a YAML file holds."""
    return parse(path.read_text(encoding="utf-8"))
