"""Run the build verification checks in parallel on executables and fixtures already built."""

import argparse
import os
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
UV_PY312 = ("uv", "run", "--no-project", "--python", "3.12", "python")
# The Python environment that the bindings step installs.
UV_SYNCED = ("uv", "run", "--no-sync", "python")


@dataclass(frozen=True)
class Check:
    """One isolated build verification command."""

    name: str
    command: tuple[str, ...]


@dataclass(frozen=True)
class CheckResult:
    """The buffered outcome and elapsed wall time of one check."""

    check: Check
    returncode: int
    seconds: float
    output: str


def unittest_discover(pattern: str, python: tuple[str, ...] = UV_PY312) -> tuple[str, ...]:
    """Return the command that runs the unit tests of `scripts` matching `pattern`."""
    return (*python, "-m", "unittest", "discover", "-s", "scripts", "-p", pattern)


def build_checks(*, with_bindings: bool = False) -> list[Check]:
    """Return the independent verification checks, in the order they are submitted."""
    # The slow fixture scripts come first, so they start first.
    checks: list[Check] = [
        Check("theorem check fixtures", ("bash", "scripts/test_check_theorems.sh")),
        Check("module system regression", ("bash", "scripts/test_module_system.sh")),
        Check("rule history fixtures", ("bash", "scripts/test_rule_history.sh")),
        Check("export proof regression", ("bash", "scripts/test_export_proofs.sh")),
        Check("proof coverage fixtures", ("bash", "scripts/test_proof_coverage.sh")),
        Check("accessor check fixtures", ("bash", "scripts/test_check_accessors.sh")),
        Check("declaration check fixtures", ("bash", "scripts/test_check_decls.sh")),
        # Compiled checks of shuffling, SHA-256 and the KZG trusted setup (subgroup, IDFT).
        Check("known answers", ("lake", "env", ".lake/build/bin/known-answers")),
        # Each pair of a consensus rule and a beacon fork keeps its tier in the baseline.
        # The baseline is scripts/proof_coverage_baseline.txt, so a change of coverage is reviewed.
        Check("proof coverage", ("lake", "env", ".lake/build/bin/proof-coverage", "--check")),
        # Every defaulting accessor of the specification, such as xs[i]!.
        # Only the sites listed in scripts/check_accessors_baseline.txt pass.
        Check("defaulting accessors", ("lake", "env", ".lake/build/bin/check-accessors")),
        Check("specification theorems", ("lake", "env", ".lake/build/bin/check-theorems")),
        # Each fork-indexed rule must compute the values in tests/execution/history/rules.tsv.
        # A pull request that changes a line names the source that requires it.
        Check("rule history", ("lake", "env", ".lake/build/bin/rule-history", "--check")),
    ]
    if with_bindings:
        # These tests import the test extra, which only the bindings step installs.
        checks.append(
            Check(
                "build pipeline regressions",
                unittest_discover("test_build_pipeline.py", UV_SYNCED),
            )
        )
    checks += [
        Check("timing report fixtures", unittest_discover("test_build_timing.py")),
        Check(
            "theorem baseline fixtures",
            (*UV_PY312, "-m", "unittest", "scripts/test_check_theorems_baseline.py"),
        ),
        Check(
            "runtime object selection regressions",
            (*UV_PY312, "-m", "unittest", "scripts/test_setup_runtime.py"),
        ),
        Check("proof shard check", (*UV_PY312, "scripts/proof_shards.py", "check")),
        Check("proof shard regressions", unittest_discover("test_proof_shards.py")),
    ]
    return checks


def run_one(check: Check, root: Path = ROOT) -> CheckResult:
    """Run one check with captured output and `ETHLIB_PREBUILT=1`."""
    env = os.environ | {"ETHLIB_PREBUILT": "1"}
    start = time.monotonic()
    try:
        completed = subprocess.run(
            check.command,
            cwd=root,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
    except OSError as error:
        # A command that cannot start is a failed check, not a lost report.
        return CheckResult(check, 127, time.monotonic() - start, f"{error}\n")
    return CheckResult(check, completed.returncode, time.monotonic() - start, completed.stdout)


def status_line(result: CheckResult) -> str:
    """Return the one-line status of a finished check."""
    status = "PASS" if result.returncode == 0 else f"FAIL (exit {result.returncode})"
    return f"{status:16s} {result.seconds:5.1f}s  {result.check.name}"


def run_all(checks: list[Check], *, workers: int, root: Path = ROOT) -> list[CheckResult]:
    """Run every check across `workers` threads, printing each status line as it finishes."""
    results: list[CheckResult] = []
    with ThreadPoolExecutor(max_workers=workers) as pool:
        futures = [pool.submit(run_one, check, root) for check in checks]
        for future in as_completed(futures):
            result = future.result()
            # Flush each line, so the log names the checks that finished if a later one hangs.
            print(status_line(result), flush=True)
            results.append(result)
    return results


def positive_int(text: str) -> int:
    """Parse a worker count of at least one."""
    value = int(text)
    if value < 1:
        raise argparse.ArgumentTypeError(f"expected at least 1, got {value}")
    return value


def main(argv: list[str] | None = None) -> int:
    """Run the checks, print one line per check, then the output of each failure."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=positive_int, default=min(4, os.cpu_count() or 1))
    parser.add_argument(
        "--with-bindings", action="store_true", help="also run the tests that need the bindings"
    )
    args = parser.parse_args(argv)

    wall_start = time.monotonic()
    results = run_all(build_checks(with_bindings=args.with_bindings), workers=args.workers)
    wall_seconds = time.monotonic() - wall_start

    failures = [result for result in results if result.returncode != 0]
    for failure in failures:
        print(f"::group::{failure.check.name}")
        sys.stdout.write(failure.output)
        if failure.output and not failure.output.endswith("\n"):
            print()
        print("::endgroup::")
        print(f"::error::{failure.check.name} failed with exit {failure.returncode}")

    step_seconds = sum(result.seconds for result in results)
    print(
        f"Ran {len(results)} checks in {wall_seconds:.1f}s "
        f"({step_seconds:.1f}s step time): {len(results) - len(failures)} passed, "
        f"{len(failures)} failed."
    )
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
