"""Check that the Lean files add no website link to an EIP that is not Final."""

# CONTRIBUTING.md asks a Lean file to link an EIP that is not Final in `ethereum/EIPs` at the pin.
# A Final EIP changes only for errata and non-normative clarifications, so its page may stay.
#
# This check enforces part of that rule, with the links to eips.ethereum.org in each Lean file.
# It fails when a file holds more of them to an EIP that is not Final than the baseline lists.
# It also fails when the file holds fewer, so that the baseline stays current.
# It does not read links into `ethereum/EIPs`, so it does not check their commit.
#
# The statuses come from `scripts/check_eip_links_statuses.tsv`, at the pinned commit.
# The table lists only the EIPs that a Lean file links at eips.ethereum.org.
# The check reads no network.
# `--refresh` rebuilds the table from the pinned commit in a git repository of `ethereum/EIPs`.

import argparse
import re
import subprocess
import sys
import tomllib
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

SOURCES = "tests/sources.toml"
REPOSITORY = "ethereum/EIPs"
STATUSES = "scripts/check_eip_links_statuses.tsv"
BASELINE = "scripts/check_eip_links_baseline.txt"
# A link to the page of an EIP on the website, with an optional `.md` and an anchor.
WEBSITE = re.compile(r"https?://eips\.ethereum\.org/EIPS/eip-(\d+)(?:\.md)?")
# The status line of the front matter of an EIP file.
STATUS_LINE = re.compile(r"^status:\s*(.+?)\s*$", re.MULTILINE)
FINAL = "Final"


def pinned_commit(root: Path) -> str:
    """The commit of `ethereum/EIPs` that `tests/sources.toml` pins."""
    sources = tomllib.loads((root / SOURCES).read_text(encoding="utf-8"))
    return sources["repositories"][REPOSITORY]["commit"]


def lean_files(root: Path) -> list[Path]:
    """The Lean files of the library that git tracks, in order."""
    listed = subprocess.run(
        ["git", "ls-files", "-z", "--", "EthLib/*.lean"],
        cwd=root,
        capture_output=True,
        check=True,
        text=True,
    ).stdout
    return [root / name for name in sorted(listed.split("\0")) if name]


def website_links(root: Path, files: list[Path]) -> list[tuple[str, int, int]]:
    """Each link to the website of the EIPs: its file, its line and the number of its EIP."""
    links = []
    for path in files:
        relative = path.relative_to(root).as_posix()
        lines = path.read_text(encoding="utf-8").splitlines()
        for number, line in enumerate(lines, start=1):
            for match in WEBSITE.finditer(line):
                links.append((relative, number, int(match.group(1))))
    return links


def read_statuses(text: str) -> tuple[str | None, dict[int, str]]:
    """The commit that the table names in its header, and the status of each EIP in it."""
    commit = None
    statuses = {}
    for line in text.splitlines():
        if line.startswith(f"# {REPOSITORY} "):
            commit = line.split()[-1]
        elif line.strip() and not line.startswith("#"):
            eip, status = line.split("\t")
            statuses[int(eip)] = status
    return commit, statuses


def read_baseline(text: str) -> Counter[tuple[str, int]]:
    """The links that remain to pin: how many each file holds to each EIP."""
    entries: Counter[tuple[str, int]] = Counter()
    for line in text.splitlines():
        if line.strip() and not line.startswith("#"):
            path, eip, count = line.split()
            entries[(path, int(eip.removeprefix("EIP-")))] = int(count)
    return entries


def pinned_url(commit: str, eip: int) -> str:
    """The link to the file of an EIP in `ethereum/EIPs` at a commit."""
    return f"https://github.com/{REPOSITORY}/blob/{commit}/EIPS/eip-{eip}.md"


def check(root: Path) -> list[str]:
    """The problems with the website links to the EIPs in the Lean files."""
    commit = pinned_commit(root)
    table_commit, statuses = read_statuses((root / STATUSES).read_text(encoding="utf-8"))
    if table_commit != commit:
        return [
            f"{STATUSES}: the statuses are at {table_commit}, but {SOURCES} pins {commit}; "
            "rebuild them with --refresh and a git repository of ethereum/EIPs"
        ]
    links = website_links(root, lean_files(root))
    problems = []
    unpinned: Counter[tuple[str, int]] = Counter()
    first: dict[tuple[str, int], int] = {}
    for path, line, eip in links:
        status = statuses.get(eip)
        if status is None:
            problems.append(
                f"{path}:{line}: EIP-{eip} is not in {STATUSES}; "
                "run --refresh with a git repository of ethereum/EIPs"
            )
        elif status != FINAL:
            unpinned[(path, eip)] += 1
            first.setdefault((path, eip), line)
    baseline = read_baseline((root / BASELINE).read_text(encoding="utf-8"))
    for key in sorted(unpinned.keys() | baseline.keys()):
        path, eip = key
        found, listed = unpinned[key], baseline[key]
        if found > listed:
            problems.append(
                f"{path}:{first[key]}: EIP-{eip} is {statuses[eip]} at {commit}, so link "
                f"{pinned_url(commit, eip)} in place of eips.ethereum.org"
            )
        elif found < listed:
            problems.append(
                f"{BASELINE}: {path} has {found} of the {listed} listed links to EIP-{eip} at "
                "eips.ethereum.org; lower or remove its entry"
            )
    return problems


def read_status(repository: Path, commit: str, eip: int) -> str:
    """The status of an EIP in the front matter of its file at a commit of `ethereum/EIPs`."""
    # Read the file from git at the commit, so an edit in the working tree changes nothing.
    name = f"{commit}:EIPS/eip-{eip}.md"
    text = subprocess.run(
        ["git", "show", name], cwd=repository, capture_output=True, check=True, text=True
    ).stdout
    match = STATUS_LINE.search(text)
    if match is None:
        raise ValueError(f"{name} has no status line")
    return match.group(1)


def refresh(root: Path, repository: Path) -> None:
    """Rebuild the statuses of the EIPs that the Lean files link, from the files at the pin."""
    commit = pinned_commit(root)
    # The repository must hold the pinned commit; a directory that is not a repository fails.
    found = subprocess.run(
        ["git", "cat-file", "-e", f"{commit}^{{commit}}"], cwd=repository, capture_output=True
    )
    if found.returncode != 0:
        raise SystemExit(f"{repository} is not a git repository that holds {commit}, the pin")
    eips = sorted({eip for _, _, eip in website_links(root, lean_files(root))})
    lines = [
        "# The status of each EIP that a Lean file links at eips.ethereum.org, at this commit.",
        "# `scripts/check_eip_links.py --refresh` rebuilds it; do not edit it by hand.",
        f"# {REPOSITORY} {commit}",
    ]
    lines += [f"{eip}\t{read_status(repository, commit, eip)}" for eip in eips]
    (root / STATUSES).write_text("\n".join(lines) + "\n", encoding="utf-8")


def main(argv: list[str]) -> int:
    """Print each problem that the check finds, and return the exit code."""
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--refresh",
        metavar="REPOSITORY",
        type=Path,
        help=f"rebuild {STATUSES} from the pinned commit in a git repository of {REPOSITORY}",
    )
    args = parser.parse_args(argv[1:])
    if args.refresh:
        refresh(ROOT, args.refresh)
        print(f"Rebuilt {STATUSES} at {pinned_commit(ROOT)}.")
        return 0
    problems = check(ROOT)
    for problem in problems:
        print(problem, file=sys.stderr)
    if not problems:
        listed = sum(read_baseline((ROOT / BASELINE).read_text(encoding="utf-8")).values())
        print(
            "No Lean file has more website links to an EIP that is not Final "
            f"than {BASELINE} lists ({listed})."
        )
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
