"""The markers `archive` and `archive_cases` of the release archives, and the parity report."""

from collections.abc import Sequence
from contextlib import suppress
from pathlib import Path

import pytest

import archives
from parity import report as parity

# The reason of each test marked `archive` that a run without the archives skips.
SKIP_REASON = archives.NO_CACHE

# The marked paths of the selected tests, by archive, until a test requests that archive.
PENDING = pytest.StashKey[dict[str, set[str]]]()


def pytest_collection_modifyitems(items: list[pytest.Item]) -> None:
    """Skip every test marked `archive` when `ETHLIB_ARCHIVES` is unset."""
    if archives.CACHE is not None:
        return
    skip = pytest.mark.skip(reason=SKIP_REASON)
    for item in items:
        if item.get_closest_marker("archive") is not None:
            item.add_marker(skip)


def _archive_cases(marker: pytest.Mark) -> tuple[str | list[str], Sequence[object]]:
    """The argument names and cases of an `archive_cases` marker; another shape raises TypeError."""
    argnames, cases = marker.args
    if isinstance(argnames, str):
        names: str | list[str] = argnames
    elif isinstance(argnames, Sequence) and all(isinstance(name, str) for name in argnames):
        names = [str(name) for name in argnames]
    else:
        raise TypeError(f"expected the argument names of the cases, got {argnames!r}")
    if not callable(cases):
        raise TypeError(f"expected a function that builds the cases, got {cases!r}")
    built = cases()
    if not isinstance(built, Sequence):
        raise TypeError(f"expected a sequence of cases, got {built!r}")
    return names, built


def pytest_generate_tests(metafunc: pytest.Metafunc) -> None:
    """Build the archive cases of a test that `archives.parametrize` marks."""
    marker = metafunc.definition.get_closest_marker("archive_cases")
    if marker is not None:
        metafunc.parametrize(*_archive_cases(marker))


def marked_paths(items: list[pytest.Item]) -> dict[str, set[str]]:
    """The paths that the `archive` markers of `items` name, by archive."""
    paths: dict[str, set[str]] = {}
    for item in items:
        marker = item.get_closest_marker("archive")
        if marker is not None and marker.args:
            paths.setdefault(marker.args[0], set()).update(marker.args[1:])
    return paths


@pytest.fixture
def archive(request: pytest.FixtureRequest) -> Path:
    """The directory of the archive that the test's marker names, with its paths unpacked."""
    # pytest types the node of a fixture request as Any, so the marker is checked here.
    marker = request.node.get_closest_marker("archive")
    if not isinstance(marker, pytest.Mark):
        raise TypeError(f"expected an archive marker on {request.node.nodeid}")
    stash = request.session.stash
    if PENDING not in stash:
        stash[PENDING] = marked_paths(request.session.items)
    # Each unpack of a new path reads the whole archive.
    # So the first test of an archive unpacks the paths of every selected test in one pass.
    if paths := stash[PENDING].pop(marker.args[0], set()):
        # An error of the shared pass comes back in the unpack of the test that it concerns.
        with suppress(archives.fetch_archives.ArchiveError):
            archives.unpack(marker.args[0], *paths)
    return archives.unpack(*marker.args)


def pytest_runtest_logreport(report: pytest.TestReport) -> None:
    """Count the outcome of a parity test."""
    parity.record(report)


def pytest_sessionfinish(session: pytest.Session) -> None:
    """Write the parity report once, in the process that holds every outcome."""
    if not hasattr(session.config, "workerinput"):
        parity.write()


def pytest_terminal_summary(terminalreporter: pytest.TerminalReporter) -> None:
    """Name the checks that did not run for want of the archives, so the skip is not silent."""
    # A worker under xdist sends its reports here, so the count covers every worker.
    skipped = [
        report
        for report in terminalreporter.stats.get("skipped", [])
        if isinstance(report.longrepr, tuple) and report.longrepr[2].endswith(SKIP_REASON)
    ]
    if not skipped:
        return
    # A parametrized case of a suite is one test of many, so only its function is named.
    checks = sorted({report.nodeid.split("[")[0] for report in skipped})
    terminalreporter.section("tests that did not run", sep="!", yellow=True, bold=True)
    terminalreporter.line(
        f"{len(skipped)} tests marked archive did not run: {SKIP_REASON}.", yellow=True
    )
    terminalreporter.line("The skipped tests, by function:")
    for check in checks:
        terminalreporter.line(f"  {check}")
