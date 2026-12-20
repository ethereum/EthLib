"""Check that the Lean files link each EIP that is not Final at a commit of `ethereum/EIPs`."""

# A Final EIP changes only to correct errata, so a link to its website page stays stable.
# An EIP in any other status can still change its rules.
# So a link to it points to its file in `ethereum/EIPs`, at the commit that the sources pin.
#
# The statuses come from `scripts/check_eip_links_statuses.tsv`, at that pinned commit.
# The check reads no network: `--refresh` rebuilds the table from a checkout at the pin.
#
# `scripts/check_eip_links_baseline.txt` lists the links that remain to pin, and may only shrink.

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
    return f"https://gh.072103.xyz/{REPOSITORY}/blob/{commit}/EIPS/eip-{eip}.md"


def check(root: Path) -> list[str]:
    """Every problem with the links to the EIPs in the Lean files."""
    commit = pinned_commit(root)
    table_commit, statuses = read_statuses((root / STATUSES).read_text(encoding="utf-8"))
    if table_commit != commit:
        return [
            f"{STATUSES}: the statuses are at {table_commit}, but {SOURCES} pins {commit}; "
            "rebuild them with --refresh and a checkout of ethereum/EIPs at the pin"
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
                "run --refresh with a checkout of ethereum/EIPs at the pin"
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


def read_status(checkout: Path, eip: int) -> str:
    """The status of an EIP in the front matter of its file in a checkout of `ethereum/EIPs`."""
    path = checkout / "EIPS" / f"eip-{eip}.md"
    match = STATUS_LINE.search(path.read_text(encoding="utf-8"))
    if match is None:
        raise ValueError(f"{path} has no status line")
    return match.group(1)


def refresh(root: Path, checkout: Path) -> None:
    """Rebuild the statuses of the EIPs that the Lean files link, from a checkout at the pin."""
    # The checkout must hold `ethereum/EIPs` at the pin; a git checkout at another commit fails.
    commit = pinned_commit(root)
    if (checkout / ".git").exists():
        head = subprocess.run(
            ["git", "rev-parse", "HEAD"], cwd=checkout, capture_output=True, check=True, text=True
        ).stdout.strip()
        if head != commit:
            raise SystemExit(f"{checkout} is at {head}, but {SOURCES} pins {commit}")
    eips = sorted({eip for _, _, eip in website_links(root, lean_files(root))})
    lines = [
        "# The status of each EIP that a Lean file links at eips.ethereum.org, at this commit.",
        "# `scripts/check_eip_links.py --refresh` rebuilds it; do not edit it by hand.",
        f"# {REPOSITORY} {commit}",
    ]
    lines += [f"{eip}\t{read_status(checkout, eip)}" for eip in eips]
    (root / STATUSES).write_text("\n".join(lines) + "\n", encoding="utf-8")


def main(argv: list[str]) -> int:
    """Print each problem that the check finds, and return the exit code."""
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--refresh",
        metavar="CHECKOUT",
        type=Path,
        help=f"rebuild {STATUSES} from a checkout of {REPOSITORY} at the pinned commit",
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
            f"Every link to an EIP that is not Final is pinned, or listed in {BASELINE} ({listed})."
        )
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
