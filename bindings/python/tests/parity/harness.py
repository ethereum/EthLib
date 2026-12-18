"""What the parity tests share: the runnable cases, the disagreements and the catalogue."""

import hashlib
import json
import re
from collections import defaultdict
from collections.abc import Callable, Iterable, Iterator, Mapping, Set
from pathlib import Path, PurePosixPath
from typing import Any, TypeAlias

import pytest

import archives
from ethlib import JsonValue
from json_values import as_list, as_object, as_str, load

from . import reorg, report
from .catalogue import BOGOTA_NETWORKS, DEVNETS, EXCLUDED_FORMATS, Case
from .runners import FORMAT_RUNNERS, NOT_YET, RUNNERS, plan, reads, runner

# The classes of a disagreement, which tests/parity/disagreements.toml defines.
CLASSES = {
    "ethlib-defect",
    "fixture-defect",
    "mocked-environment",
    "sources-disagree",
    "harness-defect",
}
# The parity test of each suite, by the suite name of its report.
TESTS = {
    "execution-spec-tests": "test_execution.py",
    **dict.fromkeys(DEVNETS, "test_devnets.py"),
    "consensus-spec-tests": "test_consensus.py",
    "fork-choice-compliance": "test_compliance.py",
    "legacytests": "test_legacy.py",
}
# The directory of the parity tests, from the repository root, where a command runs.
PARITY = Path(__file__).resolve().parent.relative_to(archives.REPO).as_posix()
# The state upstream of a disagreement starts with the day it was last checked.
AS_OF = re.compile(r"As of \d{4}-\d{2}-\d{2}, ")
# The `record_property` fixture of pytest, which attaches a property to the report of a test.
RecordProperty: TypeAlias = Callable[[str, object], None]


def runnable(cases: list[Case]) -> list[Case]:
    """The cases that a runner covers."""
    return [case for case in cases if runner(case) is not None]


def select_cases(
    cases: Iterable[Case],
    group: PurePosixPath | None,
    *,
    networks: Set[str] | None = None,
    formats: Set[str] | None = None,
) -> Iterator[Case]:
    """Select cases by network, format and archive directory, in input order."""
    return (
        case
        for case in cases
        if (networks is None or case.fork in networks)
        and (formats is None or case.group in formats)
        and (group is None or group in PurePosixPath(case.path).parents)
    )


def identity(case: Case) -> str:
    """The identity of a case in its row: a digest of its full group and its identifier."""
    return hashlib.sha256(json.dumps([case.group, case.id]).encode()).hexdigest()


def shard_of(case: Case, count: int) -> int:
    """The shard of a case among `count` shards, from a digest of its group and identifier."""
    digest = hashlib.sha256(f"{case.group}\0{case.id}".encode()).digest()
    return int.from_bytes(digest[:8], "big") % count + 1


def in_shard(cases: list[Case]) -> list[Case]:
    """The runnable cases of this run's shard."""
    index, count = report.shard()
    return [case for case in runnable(cases) if shard_of(case, count) == index]


def unpack(name: str, cases: list[Case], depth: int) -> Path:
    """The archive `name`, with the first `depth` directories of each runnable case unpacked."""
    paths = sorted({"/".join(case.path.split("/")[:depth]) for case in runnable(cases)})
    if not paths:
        return archives.cache()
    return archives.unpack(name, *paths)


def unpack_read(name: str, cases: list[Case]) -> Path:
    """The archive `name`, with every path that its runnable cases read unpacked."""
    paths = sorted({path for case in runnable(cases) for path in reads(case)})
    if not paths:
        return archives.cache()
    return archives.unpack(name, *paths)


def disagreement(
    case: Case, entries: dict[tuple[str, str | None], dict[str, str]]
) -> dict[str, str] | None:
    """Look up a fixture disagreement, preferring one for the case's group."""
    entry = entries.get((case.id, case.group))
    return entries.get((case.id, None)) if entry is None else entry


def run(
    root: Path,
    case: Case,
    suite_disagreements: dict[tuple[str, str | None], dict[str, str]],
    request: pytest.FixtureRequest,
    record_property: RecordProperty,
) -> None:
    """Run one case, which must raise the listed mismatch if it is a disagreement."""
    record_property("parity row", case.row)
    record_property("parity case", identity(case))
    entry = disagreement(case, suite_disagreements)
    if entry is not None:
        request.applymarker(archives.expected_failure(entry))
    runner(case)(root, case)


def catalogue(cases: list[Case]) -> str:
    """The counts and digest of the runnable cases of each row, and the plan for the others."""
    rows: defaultdict[str, dict[str, Any]] = defaultdict(
        lambda: {"cases": 0, "ids": [], "plans": set()}
    )
    for case in cases:
        entry = rows[case.row]
        entry["rank"] = case.rank
        entry["cases"] += 1
        if runner(case) is not None:
            entry["ids"].append(identity(case))
        else:
            entry["plans"].add(plan(case) or "no plan")
    for row, entry in rows.items():
        # The merge could not tell two cases of one identity from one case that ran twice.
        if len(set(entry["ids"])) != len(entry["ids"]):
            raise ValueError(f"two runnable cases of {row} have the same group and identifier")
    return json.dumps(
        {
            row: {
                "rank": entry["rank"],
                "cases": entry["cases"],
                "runnable": len(entry["ids"]),
                "digest": report.digest(entry["ids"]),
                "plan": "; ".join(sorted(entry["plans"])),
            }
            for row, entry in rows.items()
        }
    )


def check_groups(cases: list[Case]) -> None:
    """Every group has a runner or a plan, so that a new upstream group cannot go unnoticed."""
    missing = sorted(
        {case.group for case in cases if case.group not in RUNNERS and plan(case) is None}
    )
    assert missing == []


def unplaced_formats(index: Iterable[Mapping[str, JsonValue]]) -> list[str]:
    """The formats of a release index that are neither run, planned nor left out, by name."""
    # A plan for one fork or network does not place a format; only an entry of NOT_YET does.
    formats = {as_str(entry["format"]) for entry in index}
    return sorted(formats - FORMAT_RUNNERS.keys() - NOT_YET.keys() - EXCLUDED_FORMATS.keys())


def case_id(suite: str, ident: str, group: str | None) -> str:
    """The pytest identifier of a case in the parity test of its suite."""
    # A legacy test is one case per group, so the group tells them apart.
    if suite == "legacytests":
        return f"{group}:{ident}"
    # The devnets share one test, so the suite tells their cases apart.
    if suite in DEVNETS:
        return f"{suite}:{ident}"
    return ident


def reproduce(entry: Mapping[str, str]) -> str:
    """The command that runs the case of a disagreement alone, from the repository root."""
    suite = entry["suite"]
    ident = case_id(suite, entry["case"], entry.get("group"))
    return f'pytest -m archive "{PARITY}/{TESTS[suite]}::test_case[{ident}]"'


def _given(entry: Mapping[str, str], name: str) -> bool:
    """Whether a disagreement gives a field as text that is not empty."""
    value = entry.get(name)
    return value is not None and value != ""


def check_entry(entry: Mapping[str, str]) -> None:
    """A disagreement gives its reason, mismatch, source, class, command and state upstream."""
    # The check reads the entry alone, so it runs without the archives.
    key = (entry.get("suite"), entry.get("case"), entry.get("group"))
    assert entry.get("suite") in TESTS and _given(entry, "case"), key
    assert _given(entry, "reason") and _given(entry, "source"), key
    assert _given(entry, "mismatch"), key
    assert entry.get("class") in CLASSES, key
    # The command of a legacy case needs its group.
    assert entry["suite"] != "legacytests" or _given(entry, "group"), key
    assert entry.get("reproduce") == reproduce(entry), key
    assert AS_OF.match(entry.get("upstream", "")), key


def check_disagreements(
    cases: list[Case], suite_disagreements: dict[tuple[str, str | None], dict[str, str]]
) -> None:
    """Every disagreement names a runnable case."""
    keys = {key for case in runnable(cases) for key in ((case.id, case.group), (case.id, None))}
    for key in suite_disagreements:
        assert key in keys, key


def reorg_parts(name: str, cases: list[Case]) -> dict[Case, str | None]:
    """Each reorg case outside Bogota, with the unspecified part of a node it needs, or `None`."""
    # Every reorg case at a Bogota network already has the plan of its network.
    chosen = [
        case
        for case in cases
        if case.group == "blockchain_test_engine_reorg" and case.fork not in BOGOTA_NETWORKS
    ]
    if not chosen:
        return {}
    root = archives.unpack(name, *sorted({case.path for case in chosen}))
    parts: dict[Case, str | None] = {}
    for case in chosen:
        # The steps are read here, not through the runner, so that the check stays apart from it.
        pending = list(as_list(as_object(load(root / case.path), case.id), "steps"))
        needed: set[str] = set()
        while pending:
            step = as_object(pending.pop())
            if (part := reorg.UNSPECIFIED.get(as_str(step, "type"))) is not None:
                needed.add(part)
            for branch in as_object(step.get("branches", {})).values():
                pending.extend(as_list(branch))
        assert len(needed) <= 1, (case.id, needed)
        parts[case] = next(iter(needed), None)
    return parts


def check_reorg_plans(parts: Mapping[Case, str | None]) -> None:
    """Check that a reorg case has no runner, and its part as plan, exactly when it needs a part."""
    assert parts
    for case, part in parts.items():
        assert (runner(case) is None, plan(case)) == (part is not None, part), case.id
