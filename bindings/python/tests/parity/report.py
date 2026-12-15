"""The parity report: passed, disagreed, failed and not yet runnable cases, per row."""

import hashlib
import json
import os
from collections import Counter, defaultdict
from collections.abc import Mapping, Sequence
from pathlib import Path
from typing import TYPE_CHECKING, Final, TypedDict

# The report module also loads by path, from scripts/merge_parity.py, where pytest may be absent.
if TYPE_CHECKING:
    import pytest

# The environment variable that names the shard of a run, as `k/n` with 1 <= k <= n.
# Without it a run takes every case, as the one shard of one.
SHARD = "ETHLIB_PARITY_SHARD"
# The environment variable that names the Markdown file of the report.
ENVIRONMENT = "ETHLIB_PARITY_REPORT"
# The environment variable that names the JSON file of the counts, which shards merge.
DATA = "ETHLIB_PARITY_DATA"


class Row(TypedDict):
    """The catalogue of a row: its rank, its cases, how many run, and the plans for the others."""

    rank: int
    cases: int
    runnable: int
    digest: str
    plan: str


class Counts(TypedDict):
    """The shard number and count, catalogue, case identities and outcomes of one shard."""

    index: int
    count: int
    identities: Mapping[str, list[str]]
    catalogue: Mapping[str, Row]
    outcomes: Mapping[str, Mapping[str, int]]


# The outcomes that a run case can have.
OUTCOMES: Final = ("passed", "disagreed", "failed")

# Each case and its outcome, and the catalogue of each suite, as the tests record them.
_outcomes: dict[str, Counter[str]] = defaultdict(Counter)
_catalogue: dict[str, Row] = {}
_identities: dict[str, list[str]] = defaultdict(list)


def shard() -> tuple[int, int]:
    """The shard of this run and the number of shards, from `ETHLIB_PARITY_SHARD`."""
    value = os.environ.get(SHARD, "1/1")
    index, _, count = value.partition("/")
    if not (index.isdigit() and count.isdigit() and 1 <= int(index) <= int(count)):
        raise ValueError(f"{SHARD} is {value!r}, not k/n with 1 <= k <= n")
    return int(index), int(count)


def digest(identities: Sequence[str]) -> str:
    """The digest of the sorted case identities of a row, which worker order cannot change."""
    return hashlib.sha256(json.dumps(sorted(identities)).encode()).hexdigest()


def _count(row: Mapping[object, object], name: str) -> int:
    """A count of a catalogue row or of the outcomes of a row; another value raises TypeError."""
    value = row.get(name)
    if isinstance(value, bool) or not isinstance(value, int):
        raise TypeError(f"expected an integer {name}, got {value!r}")
    return value


def _row(value: object) -> Row:
    """A row of the catalogue that a parity test records; a wrong shape or count raises an error."""
    if not isinstance(value, dict):
        raise TypeError(f"expected a catalogue row, got {value!r}")
    plan = value.get("plan")
    if not isinstance(plan, str):
        raise TypeError(f"expected a plan in a catalogue row, got {plan!r}")
    rank, cases, runnable = (_count(value, name) for name in ("rank", "cases", "runnable"))
    if not 0 <= runnable <= cases:
        raise ValueError(f"expected 0 <= runnable <= cases, got runnable={runnable}, cases={cases}")
    expected = value.get("digest")
    if not isinstance(expected, str):
        raise TypeError(f"expected the digest of the runnable cases, got {expected!r}")
    return {"rank": rank, "cases": cases, "runnable": runnable, "plan": plan, "digest": expected}


def _rows(rows: object) -> dict[str, Row]:
    """The rows of a catalogue, each by its name; a wrong shape or count raises an error."""
    if not isinstance(rows, dict):
        raise TypeError(f"expected the catalogue as a JSON object, got {rows!r}")
    catalogue: dict[str, Row] = {}
    for row, value in rows.items():
        if not isinstance(row, str):
            raise TypeError(f"expected the name of a catalogue row, got {row!r}")
        catalogue[row] = _row(value)
    return catalogue


def _catalogue_of(text: object) -> dict[str, Row]:
    """The catalogue that a parity test records as JSON; a wrong shape or count raises an error."""
    if not isinstance(text, str):
        raise TypeError(f"expected the catalogue as JSON text, got {text!r}")
    return _rows(json.loads(text))


def _counts(value: object) -> Counts:
    """The counts of one shard, from its JSON file; a wrong shape or count raises an error."""
    if not isinstance(value, dict):
        raise TypeError(f"expected the counts of a shard, got {value!r}")
    outcomes = value.get("outcomes")
    if not isinstance(outcomes, dict):
        raise TypeError(f"expected the outcomes of a shard, got {outcomes!r}")
    done: dict[str, dict[str, int]] = {}
    for row, counts in outcomes.items():
        if not isinstance(row, str) or not isinstance(counts, dict):
            raise TypeError(f"expected the outcomes of a row by its name, got {row!r}: {counts!r}")
        done[row] = {}
        for outcome in counts:
            if not isinstance(outcome, str):
                raise TypeError(f"expected the name of an outcome, got {outcome!r}")
            if outcome not in OUTCOMES:
                raise ValueError(
                    f"expected passed, disagreed or failed in {row!r}, got {outcome!r}"
                )
            count = _count(counts, outcome)
            if count < 0:
                raise ValueError(f"expected a nonnegative {outcome} count in {row!r}, got {count}")
            done[row][outcome] = count
    catalogue = _rows(value.get("catalogue"))
    index, count = _count(value, "index"), _count(value, "count")
    if not 1 <= index <= count:
        raise ValueError(f"expected a shard k/n with 1 <= k <= n, got {index}/{count}")
    recorded = value.get("identities")
    if not isinstance(recorded, dict):
        raise TypeError(f"expected the case identities by row, got {recorded!r}")
    identities: dict[str, list[str]] = {}
    for row, ids in recorded.items():
        if not isinstance(row, str):
            raise TypeError(f"expected the name of a row of case identities, got {row!r}")
        if not isinstance(ids, list) or not all(isinstance(i, str) for i in ids):
            raise TypeError(f"expected a list of case identities for {row!r}, got {ids!r}")
        identities[row] = ids
    return {
        "catalogue": catalogue,
        "outcomes": done,
        "index": index,
        "count": count,
        "identities": identities,
    }


def record(report: "pytest.TestReport") -> None:
    """Count the outcome of one parity test report, and record the identity of its case."""
    properties = dict(report.user_properties)
    if "parity catalogue" in properties and report.when == "call":
        _catalogue.update(_catalogue_of(properties["parity catalogue"]))
    row = properties.get("parity row")
    if row is None:
        return
    if not isinstance(row, str):
        raise TypeError(f"expected the parity row as text, got {row!r}")
    if report.when == "call" and report.passed:
        _outcomes[row]["passed"] += 1
    elif report.when == "call" and report.skipped and hasattr(report, "wasxfail"):
        _outcomes[row]["disagreed"] += 1
    elif report.failed:
        _outcomes[row]["failed"] += 1
    else:
        return
    identity = properties.get("parity case")
    if not isinstance(identity, str):
        raise TypeError(f"expected a case identity for {row!r}, got {identity!r}")
    _identities[row].append(identity)


def _percent(part: int, whole: int) -> str:
    return f"{100 * part / whole:.1f} %" if whole else "-"


def markdown() -> str:
    """The report as Markdown: one table per suite, one row per preset, fork and runner."""
    lines = ["# Parity with the official test suites", ""]
    lines.append("A case passes, disagrees for a listed reason, fails, or waits for a runner.")
    lines.append("")
    by_suite: defaultdict[str, list[str]] = defaultdict(list)
    order = sorted(_catalogue, key=lambda row: (row.split(" ")[:2], _catalogue[row]["rank"], row))
    for row in order:
        by_suite[row.split(" ")[0]].append(row)
    for suite, rows in by_suite.items():
        lines += [
            f"## {suite}",
            "",
            "| Preset | Fork | Runner | Cases | Passed | Disagreed | Failed | "
            "Not yet runnable | Passed of all | Waits for |",
            "| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |",
        ]
        for row in rows:
            _, preset, fork, runner = row.split(" ")
            entry, done = _catalogue[row], _outcomes[row]
            waiting = entry["cases"] - entry["runnable"]
            lines.append(
                f"| {preset} | {fork} | {runner} | {entry['cases']} | {done['passed']} | "
                f"{done['disagreed']} | {done['failed']} | {waiting} | "
                f"{_percent(done['passed'], entry['cases'])} | {entry['plan'] or ''} |"
            )
        total: Counter[str] = Counter()
        for row in rows:
            total.update({"cases": _catalogue[row]["cases"], **_outcomes[row]})
        lines += [
            "",
            f"In all, {total['passed']} of {total['cases']} cases pass "
            f"({_percent(total['passed'], total['cases'])}).",
            f"{total['disagreed']} disagree for a listed reason, and {total['failed']} fail.",
            "",
        ]
    return "\n".join(lines)


def merge(shards: Sequence[object]) -> list[str]:
    """Merge the shards of one run, and list the problems of their shards, catalogues and cases."""
    _catalogue.clear()
    _outcomes.clear()
    _identities.clear()
    problems = []
    indices: set[int] = set()
    mismatched: set[str] = set()
    first: Mapping[str, Row] | None = None
    same_catalogue = True
    parsed = [_counts(counts) for counts in shards]
    for count in sorted({counts["count"] for counts in parsed} - {len(shards)}):
        problems.append(f"expected {count} shards, got {len(shards)}")
    for counts in parsed:
        index, count = counts["index"], counts["count"]
        if index in indices:
            problems.append(f"repeated parity shard {index}/{count}")
        indices.add(index)
        for row in sorted(set(counts["identities"]) | set(counts["outcomes"])):
            ids = counts["identities"].get(row, [])
            if len(ids) != sum(counts["outcomes"].get(row, {}).values()):
                problems.append(f"shard {index}/{count}: case and outcome counts differ for {row}")
                mismatched.add(row)
            _identities[row].extend(ids)
        catalogue = counts["catalogue"]
        if first is None:
            first = catalogue
        elif catalogue != first:
            same_catalogue = False
        _catalogue.update(catalogue)
        for row, done in counts["outcomes"].items():
            _outcomes[row].update(done)
    if not same_catalogue:
        problems.append("the shards hold different catalogues")
    elif not _catalogue:
        problems.append("the shards hold no catalogue rows")
    for row in sorted(set(_catalogue) | set(_outcomes)):
        runnable = _catalogue[row]["runnable"] if row in _catalogue else 0
        ran = sum(_outcomes[row].values())
        if ran != runnable:
            problems.append(f"{row}: {ran} outcomes for {runnable} runnable cases")
        elif row in mismatched or row not in _catalogue:
            # With incomplete records we cannot tell which cases ran.
            # A row outside the catalogue that ran nothing has no case to check.
            continue
        elif len(set(_identities[row])) != ran:
            problems.append(f"{row}: a case ran more than once")
        elif digest(_identities[row]) != _catalogue[row]["digest"]:
            problems.append(f"{row}: the cases run differ from the runnable cases")
    return problems


def write() -> None:
    """Write the report to the file that `ETHLIB_PARITY_REPORT` names, and to the job summary."""
    if not _catalogue:
        return
    if path := os.environ.get(DATA, ""):
        index, count = shard()
        counts = {
            "catalogue": _catalogue,
            "outcomes": _outcomes,
            "index": index,
            "count": count,
            "identities": _identities,
        }
        Path(path).write_text(json.dumps(counts, sort_keys=True), encoding="utf-8")
    text = markdown()
    for variable in (ENVIRONMENT, "GITHUB_STEP_SUMMARY"):
        if path := os.environ.get(variable, ""):
            with Path(path).open("a", encoding="utf-8") as out:
                out.write(text + "\n")
