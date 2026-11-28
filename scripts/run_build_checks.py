"""Run independent EthLib build verification checks in parallel with buffered output."""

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


@dataclass(frozen=True)
class Check:
    """One isolated build verification command."""

    name: str
    command: tuple[str, ...]
    cwd: Path | None = None
    env: tuple[tuple[str, str], ...] = ()


@dataclass(frozen=True)
class CheckResult:
    """The buffered outcome and elapsed wall time of one check."""

    check: Check
    returncode: int
    seconds: float
    output: str


def build_checks(
    root: Path = ROOT, *, with_bindings: bool = False, with_downstream: bool = False
) -> list[Check]:
    """Return the independent verification checks ordered longest-first for scheduling."""
    checks: list[Check] = [
        Check("theorem check fixtures", ("bash", "scripts/test_check_theorems.sh")),
        Check("module system regression", ("bash", "scripts/test_module_system.sh")),
        Check("rule history fixtures", ("bash", "scripts/test_rule_history.sh")),
        Check("export proof regression", ("bash", "scripts/test_export_proofs.sh")),
        Check("proof coverage fixtures", ("bash", "scripts/test_proof_coverage.sh")),
        Check("accessor check fixtures", ("bash", "scripts/test_check_accessors.sh")),
        Check("known answers", ("lake", "env", ".lake/build/bin/known-answers")),
        Check("proof coverage", ("lake", "env", ".lake/build/bin/proof-coverage", "--check")),
        Check("defaulting accessors", ("lake", "env", ".lake/build/bin/check-accessors")),
        Check("specification theorems", ("lake", "env", ".lake/build/bin/check-theorems")),
        Check("rule history", ("lake", "env", ".lake/build/bin/rule-history", "--check")),
        Check("declaration check fixtures", ("bash", "scripts/test_check_decls.sh")),
    ]
    if with_bindings:
        # These tests import the test extra, which only the bindings step installs.
        checks.append(
            Check(
                "build pipeline regressions",
                (
                    "uv",
                    "run",
                    "--no-sync",
                    "python",
                    "-m",
                    "unittest",
                    "discover",
                    "-s",
                    "scripts",
                    "-p",
                    "test_build_pipeline.py",
                ),
            )
        )
    if with_downstream:
        checks.append(
            Check(
                "downstream package",
                ("lake", "build", "--wfail"),
                cwd=root / "tests" / "downstream",
                env=(("MATHLIB_NO_CACHE_ON_UPDATE", "1"),),
            )
        )
    checks.extend(
        [
            Check(
                "timing report fixtures",
                (
                    *UV_PY312,
                    "-m",
                    "unittest",
                    "discover",
                    "-s",
                    "scripts",
                    "-p",
                    "test_build_timing.py",
                ),
            ),
            Check(
                "theorem baseline fixtures",
                (*UV_PY312, "-m", "unittest", "scripts/test_check_theorems_baseline.py"),
            ),
            Check(
                "runtime object selection regressions",
                (*UV_PY312, "-m", "unittest", "scripts/test_setup_runtime.py"),
            ),
            Check("proof shard check", (*UV_PY312, "scripts/proof_shards.py", "check")),
            Check(
                "proof shard regressions",
                (
                    *UV_PY312,
                    "-m",
                    "unittest",
                    "discover",
                    "-s",
                    "scripts",
                    "-p",
                    "test_proof_shards.py",
                ),
            ),
            Check(
                "build check runner regressions",
                (
                    *UV_PY312,
                    "-m",
                    "unittest",
                    "discover",
                    "-s",
                    "scripts",
                    "-p",
                    "test_run_build_checks.py",
                ),
            ),
        ]
    )
    return checks


def run_one(check: Check, root: Path = ROOT) -> CheckResult:
    """Run one check with captured output and `ETHLIB_PREBUILT=1`."""
    env = os.environ.copy()
    env["ETHLIB_PREBUILT"] = "1"
    for key, value in check.env:
        env[key] = value
    start = time.monotonic()
    completed = subprocess.run(
        check.command,
        cwd=check.cwd or root,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        check=False,
    )
    return CheckResult(
        check=check,
        returncode=completed.returncode,
        seconds=time.monotonic() - start,
        output=completed.stdout,
    )


def run_all(checks: list[Check], *, workers: int, root: Path = ROOT) -> list[CheckResult]:
    """Run every check concurrently across up to `workers` threads and return all results."""
    results: list[CheckResult] = []
    with ThreadPoolExecutor(max_workers=max(1, workers)) as pool:
        futures = [pool.submit(run_one, check, root) for check in checks]
        for future in as_completed(futures):
            results.append(future.result())
    return results


def main(argv: list[str] | None = None) -> int:
    """CLI entry point for running independent build verification checks in parallel."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=min(4, os.cpu_count() or 1))
    parser.add_argument("--with-bindings", action="store_true")
    parser.add_argument("--with-downstream", action="store_true")
    parser.add_argument("--list", action="store_true", help="print check names and exit")
    args = parser.parse_args(argv)

    checks = build_checks(
        ROOT, with_bindings=args.with_bindings, with_downstream=args.with_downstream
    )
    if args.list:
        for check in checks:
            print(check.name)
        return 0

    wall_start = time.monotonic()
    results = run_all(checks, workers=args.workers, root=ROOT)
    wall_seconds = time.monotonic() - wall_start

    failures: list[CheckResult] = []
    for result in sorted(results, key=lambda r: (r.returncode == 0, -r.seconds, r.check.name)):
        status = "PASS" if result.returncode == 0 else f"FAIL (exit {result.returncode})"
        print(f"{status:16s} {result.seconds:5.1f}s  {result.check.name}")
        if result.returncode != 0:
            failures.append(result)

    for failure in failures:
        print(f"::group::{failure.check.name}")
        sys.stdout.write(failure.output)
        if failure.output and not failure.output.endswith("\n"):
            print()
        print("::endgroup::")

    total_step = sum(r.seconds for r in results)
    print(
        f"Ran {len(results)} checks in {wall_seconds:.1f}s "
        f"({total_step:.1f}s step time): {len(results) - len(failures)} passed, "
        f"{len(failures)} failed."
    )
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
