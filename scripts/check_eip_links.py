"""Check the website links to EIPs in the Lean files against the baseline and the statuses."""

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
import sys
import tomllib
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
from typing import Final

from git_files import GitError, git, listed_files

ROOT: Final = Path(__file__).resolve().parent.parent

SOURCES: Final = "tests/sources.toml"
REPOSITORY: Final = "ethereum/EIPs"
STATUSES: Final = "scripts/check_eip_links_statuses.tsv"
BASELINE: Final = "scripts/check_eip_links_baseline.txt"
# A link to the page of an EIP on the website; only the number of the EIP is read.
WEBSITE: Final = re.compile(r"https?://eips\.ethereum\.org/EIPS/eip-(\d+)")
# The status line of the front matter of an EIP file, with a value on the same line.
STATUS_LINE: Final = re.compile(r"^status:[ \t]*(\S.*?)[ \t]*$", re.MULTILINE)
# One entry of the baseline: the file, the EIP, and a positive number of links.
ENTRY: Final = re.compile(r"(\S+) EIP-(\d+) ([1-9]\d*)")
FINAL: Final = "Final"
# The status of an ERC whose file moved out of `ethereum/EIPs`, so no commit there holds its text.
MOVED: Final = "Moved"


@dataclass(frozen=True)
class Link:
    """A link to the website of the EIPs: its file, its line and the number of its EIP."""

    path: str
    line: int
    eip: int


def pinned_commit(root: Path) -> str:
    """The commit of `ethereum/EIPs` that `tests/sources.toml` pins."""
    sources = tomllib.loads((root / SOURCES).read_text(encoding="utf-8"))
    commit: str = sources["repositories"][REPOSITORY]["commit"]
    return commit


def website_links(root: Path) -> list[Link]:
    """Each link to the website of the EIPs in the Lean files under `EthLib/`, in order."""
    links: list[Link] = []
    for path in listed_files(root, "EthLib/*.lean"):
        lines = (root / path).read_text(encoding="utf-8").splitlines()
        for number, line in enumerate(lines, start=1):
            links.extend(Link(path, number, int(match[1])) for match in WEBSITE.finditer(line))
    return links


def read_statuses(text: str) -> tuple[str | None, dict[int, str], list[str]]:
    """The commit that the table names in its header, the status of each EIP, and bad lines."""
    commit = None
    statuses: dict[int, str] = {}
    problems: list[str] = []
    for number, line in enumerate(text.splitlines(), start=1):
        if line.startswith(f"# {REPOSITORY} "):
            commit = line.removeprefix(f"# {REPOSITORY} ").strip()
        elif line.strip() and not line.startswith("#"):
            match = re.fullmatch(r"(\d+)\t(\S.*)", line)
            if match is None:
                problems.append(f"{STATUSES}:{number}: expected an EIP number, a tab and a status")
            else:
                statuses[int(match[1])] = match[2]
    return commit, statuses, problems


def read_baseline(text: str) -> tuple[Counter[tuple[str, int]], list[str]]:
    """The links that remain to pin, how many each file holds to each EIP, and bad lines."""
    entries: Counter[tuple[str, int]] = Counter()
    problems: list[str] = []
    for number, line in enumerate(text.splitlines(), start=1):
        if not line.strip() or line.startswith("#"):
            continue
        match = ENTRY.fullmatch(line)
        if match is None:
            problems.append(f"{BASELINE}:{number}: expected a file, EIP-<number> and a count")
            continue
        key = (match[1], int(match[2]))
        # A second entry for the same file and EIP would hide a raised count in a diff.
        if key in entries:
            problems.append(f"{BASELINE}:{number}: a second entry for {key[0]} EIP-{key[1]}")
        entries[key] = int(match[3])
    return entries, problems


def pinned_url(commit: str, eip: int) -> str:
    """The link to the file of an EIP in `ethereum/EIPs` at a commit."""
    return f"https://github.com/{REPOSITORY}/blob/{commit}/EIPS/eip-{eip}.md"


def check(root: Path) -> list[str]:
    """The problems with the website links to the EIPs in the Lean files."""
    commit = pinned_commit(root)
    table_commit, statuses, problems = read_statuses((root / STATUSES).read_text(encoding="utf-8"))
    if table_commit is None:
        return [*problems, f"{STATUSES}: no '# {REPOSITORY} <commit>' header; rebuild it"]
    if table_commit != commit:
        return [
            *problems,
            f"{STATUSES}: the statuses are at {table_commit}, but {SOURCES} pins {commit}; "
            "rebuild them with --refresh and a git repository of ethereum/EIPs",
        ]
    unpinned: Counter[tuple[str, int]] = Counter()
    first: dict[tuple[str, int], int] = {}
    for link in website_links(root):
        status = statuses.get(link.eip)
        if status is None:
            problems.append(
                f"{link.path}:{link.line}: EIP-{link.eip} is not in {STATUSES}; "
                "run --refresh with a git repository of ethereum/EIPs"
            )
        elif status != FINAL:
            unpinned[(link.path, link.eip)] += 1
            first.setdefault((link.path, link.eip), link.line)
    baseline, malformed = read_baseline((root / BASELINE).read_text(encoding="utf-8"))
    problems += malformed
    for key in sorted(unpinned.keys() | baseline.keys()):
        path, eip = key
        # A link to an EIP missing from the table is reported above, and is not counted.
        if eip not in statuses:
            continue
        found, listed = unpinned[key], baseline[key]
        if found > listed:
            problems.append(
                f"{path}:{first[key]}: EIP-{eip} is {statuses[eip]} at {commit}, so link "
                f"{pinned_url(commit, eip)} in place of eips.ethereum.org; "
                f"the file has {found} such links and {BASELINE} lists {listed}"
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
    try:
        text = git(repository, "show", name)
    except GitError as error:
        raise SystemExit(f"EIP-{eip} has no file at the pin: {error}") from error
    match = STATUS_LINE.search(text)
    if match is None:
        raise SystemExit(f"{name} has no status line")
    status = match[1]
    # A moved ERC keeps only a stub in `ethereum/EIPs`, so a pinned link there shows no rules.
    if status == MOVED:
        raise SystemExit(f"EIP-{eip} moved out of {REPOSITORY}; link it in its new repository")
    return status


def refresh(root: Path, repository: Path) -> None:
    """Rebuild the statuses of the EIPs that the Lean files link, from the files at the pin."""
    commit = pinned_commit(root)
    # The repository must hold the pinned commit; a directory that is not a repository fails.
    if not repository.is_dir():
        raise SystemExit(f"{repository} is not a directory")
    try:
        git(repository, "cat-file", "-e", f"{commit}^{{commit}}")
    except GitError as error:
        raise SystemExit(
            f"{repository} is not a git repository that holds {commit}, the pin: {error}"
        ) from error
    eips = sorted({link.eip for link in website_links(root)})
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
        baseline, _ = read_baseline((ROOT / BASELINE).read_text(encoding="utf-8"))
        print(
            "Each Lean file holds the website links to EIPs that are not Final "
            f"that {BASELINE} lists ({sum(baseline.values())})."
        )
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
