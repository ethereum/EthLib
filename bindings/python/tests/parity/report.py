"""The parity report: passed, disagreed, failed and not yet runnable cases, per row."""

import json
import os
from collections import Counter, defaultdict
from collections.abc import Mapping, Sequence
from pathlib import Path
from typing import TYPE_CHECKING, Final, TypedDict

# The report module also loads by path, from scripts/merge_parity.py, where pytest may be absent.
if TYPE_CHECKING:
    import pytest

# The environment variable that names the Markdown file of the report.
ENVIRONMENT = "ETHLIB_PARITY_REPORT"
# The environment variable that names the JSON file of the counts, which shards merge.
DATA = "ETHLIB_PARITY_DATA"


class Row(TypedDict):
    """The catalogue of a row: its rank, its cases, how many run, and the plans for the others."""

    rank: int
    cases: int
    runnable: int
    plan: str


class Counts(TypedDict):
    """The counts of one shard: the catalogue of each row, and the outcomes of its run cases."""

    catalogue: Mapping[str, Row]
    outcomes: Mapping[str, Mapping[str, int]]


# The outcomes that a run case can have.
OUTCOMES: Final = ("passed", "disagreed", "failed")

# The outcome of each run case, and the catalogue of each suite, as the tests record them.
_outcomes: dict[str, Counter[str]] = defaultdict(Counter)
_catalogue: dict[str, Row] = {}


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
    return {"rank": rank, "cases": cases, "runnable": runnable, "plan": plan}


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
    return {"catalogue": _rows(value.get("catalogue")), "outcomes": done}


def record(report: "pytest.TestReport") -> None:
    """Count the outcome of one test report of a parity test."""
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
    """Merge the outcomes and check them against one nonempty catalogue shared by all shards."""
    _catalogue.clear()
    _outcomes.clear()
    first: Mapping[str, Row] | None = None
    same_catalogue = True
    for counts in map(_counts, shards):
        catalogue = counts["catalogue"]
        if first is None:
            first = catalogue
        elif catalogue != first:
            same_catalogue = False
        _catalogue.update(catalogue)
        for row, done in counts["outcomes"].items():
            _outcomes[row].update(done)
    problems = []
    if not same_catalogue:
        problems.append("the shards hold different catalogues")
    elif not _catalogue:
        problems.append("the shards hold no catalogue rows")
    for row in sorted(set(_catalogue) | set(_outcomes)):
        runnable = _catalogue[row]["runnable"] if row in _catalogue else 0
        ran = sum(_outcomes[row].values())
        if ran != runnable:
            problems.append(f"{row}: {ran} outcomes for {runnable} runnable cases")
    return problems


def write() -> None:
    """Write the report to the file that `ETHLIB_PARITY_REPORT` names, and to the job summary."""
    if not _catalogue:
        return
    if path := os.environ.get(DATA, ""):
        counts = {"catalogue": _catalogue, "outcomes": _outcomes}
        Path(path).write_text(json.dumps(counts, sort_keys=True), encoding="utf-8")
    text = markdown()
    for variable in (ENVIRONMENT, "GITHUB_STEP_SUMMARY"):
        if path := os.environ.get(variable, ""):
            with Path(path).open("a", encoding="utf-8") as out:
                out.write(text + "\n")
