"""The release archives of `tests/sources.toml`, and the cases on which EthLib disagrees."""

import importlib.util
import sys
from collections.abc import Callable, Mapping, Sequence
from pathlib import Path
from types import ModuleType
from typing import TYPE_CHECKING

import pytest

from raising import raises

# The test of each wheel runs the suites on Python 3.10 too.
if sys.version_info >= (3, 11):
    import tomllib
else:
    import tomli as tomllib

REPO = Path(__file__).resolve().parents[3]


def _load_fetcher() -> ModuleType:
    """The fetcher, loaded by path, since `scripts` is not a package."""
    path = REPO / "scripts" / "fetch_archives.py"
    spec = importlib.util.spec_from_file_location("fetch_archives", path)
    if spec is None or spec.loader is None:
        raise ImportError(f"no loader for {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


# The checker reads the fetcher by name, as `scripts` is one of its roots.
if TYPE_CHECKING:
    import fetch_archives
else:
    fetch_archives = _load_fetcher()

# The cache, or `None` when the archives are not to be read.
CACHE = fetch_archives.cache_from_environment()

# Why no archive is read when the cache is not set.
NO_CACHE = f"set {fetch_archives.ENVIRONMENT} to a cache directory to read the release archives"


def cache() -> Path:
    """The cache; without one, raise ArchiveError, as no archive can be read."""
    if CACHE is None:
        raise fetch_archives.ArchiveError(NO_CACHE)
    return CACHE


# The cases of the official suites on which EthLib knowingly disagrees.
DISAGREEMENTS_FILE = REPO / "tests" / "parity" / "disagreements.toml"


class MismatchError(AssertionError):
    """A difference from a fixture, whose message a listed disagreement gives as its mismatch."""


def expected_failure(entry: Mapping[str, str]) -> pytest.MarkDecorator:
    """Require the listed difference at its check, and fail on an unexpected pass."""
    return pytest.mark.xfail(
        strict=True, raises=raises(MismatchError, entry["mismatch"]), reason=entry["reason"]
    )


# An entry is a dict of strings: a TypedDict would need the functional form for the `class` key.
def _entry(table: object) -> dict[str, str]:
    """A disagreement of the file, each of its fields a string; any other value raises TypeError."""
    if not isinstance(table, dict):
        raise TypeError(f"expected a disagreement table, got {table!r}")
    entry: dict[str, str] = {}
    for field, value in table.items():
        if not isinstance(field, str) or not isinstance(value, str):
            raise TypeError(f"expected a string field of a disagreement, got {field!r} = {value!r}")
        entry[field] = value
    return entry


def disagreement_entries() -> list[dict[str, str]]:
    """Every listed disagreement, of every suite, in the order of the file."""
    tables = tomllib.loads(DISAGREEMENTS_FILE.read_text()).get("disagreement", [])
    if not isinstance(tables, list):
        raise TypeError(f"expected an array of disagreement tables, got {tables!r}")
    return [_entry(table) for table in tables]


def disagreements(suite: str) -> dict[tuple[str, str | None], dict[str, str]]:
    """The listed disagreements of a suite, by case and group.

    An entry without a group holds for every group of its case.
    """
    return {
        (entry["case"], entry.get("group")): entry
        for entry in disagreement_entries()
        if entry["suite"] == suite
    }


def unpack(name: str, *paths: str) -> Path:
    """The directory of the archive `name`, with every member under `paths` unpacked."""
    return fetch_archives.unpack(fetch_archives.load(REPO)[name], cache(), list(paths))


def download(name: str) -> Path:
    """The file of the archive `name`, for a pinned file that is used as it is, not unpacked."""
    return fetch_archives.download(fetch_archives.load(REPO)[name], cache())


def parametrize(
    argnames: str | Sequence[str], cases: Callable[[], Sequence[object]]
) -> pytest.MarkDecorator:
    """Parametrize a test with the cases of an archive, built when pytest collects the test."""
    # A module that imports this test module for its tables then reads no archive.
    # The hook pytest_generate_tests of conftest.py builds the cases that the marker names.
    return pytest.mark.archive_cases(argnames, cases)
