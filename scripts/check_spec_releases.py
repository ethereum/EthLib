"""Report newer releases of the pinned test suites, their unplaced assets and the next fork."""

# uv run --no-project --python 3.12 python scripts/check_spec_releases.py

import json
import os
import sys
import tomllib
import urllib.error
import urllib.parse
import urllib.request
from collections.abc import Iterable, Mapping, Set
from dataclasses import dataclass
from pathlib import Path
from typing import Final

ROOT = Path(__file__).resolve().parent.parent
SOURCES = "tests/sources.toml"

# The seconds that one socket operation may wait, so that a stalled API fails the check.
TIMEOUT: Final = 30

# The most releases that one page of the API lists.
PER_PAGE: Final = 100

# The pages that the API serves to a token: it lists the first 10000 results, or 1000 without one.
# A full last page may hide older releases, so the check fails rather than report on them.
MAX_RELEASE_PAGES: Final = 10000 // PER_PAGE

# The repositories whose releases the parity suites follow.
WATCHED = ("ethereum/consensus-specs", "ethereum/execution-specs")

# The next execution fork, whose rules wait until its tests leave the devnet branches.
# Its tests appear in this directory once an EIP merges into the fork branch.
NEXT_FORK = ("ethereum/execution-specs", "tests/bogota")


@dataclass(frozen=True)
class Release:
    """One release: its tag, its publication time and whether it is a pre-release."""

    tag: str
    published: str
    prerelease: bool


def line_of(tag: str) -> str:
    """The release line of a tag: the part before `@`, such as `tests` or `tests-bogota-devnet`."""
    return tag.partition("@")[0] if "@" in tag else ""


def pins(root: Path = ROOT) -> list[tuple[str, str]]:
    """Each pinned release of a watched repository, as its repository and its tag."""
    config = tomllib.loads((root / SOURCES).read_text(encoding="utf-8"))
    found = [
        (name, entry["release"])
        for name, entry in config.get("repositories", {}).items()
        if name in WATCHED and "release" in entry
    ]
    # A release line followed beside the pin, such as a devnet release, names its own release.
    found += [
        (entry["repository"], entry["release"])
        for entry in config.get("archives", {}).values()
        if entry.get("repository") in WATCHED and "release" in entry
    ]
    return sorted(set(found))


def _get(path: str):
    """The JSON answer of the GitHub API to `path`."""
    url = f"https://api.github.com/{path}"
    request = urllib.request.Request(url, headers={"Accept": "application/vnd.github+json"})
    if token := os.environ.get("GITHUB_TOKEN"):
        request.add_header("Authorization", f"Bearer {token}")
    try:
        with urllib.request.urlopen(request, timeout=TIMEOUT) as response:
            return json.load(response)
    except TimeoutError as error:
        raise TimeoutError(f"{url}: no answer within {TIMEOUT} seconds") from error
    except urllib.error.URLError as error:
        # A timeout while connecting arrives wrapped, as the reason of a `URLError`.
        if isinstance(error.reason, TimeoutError):
            raise TimeoutError(f"{url}: no answer within {TIMEOUT} seconds") from error
        raise


def holds(repository: str, ref: str, directory: str) -> bool:
    """Whether the tree of `ref` in the repository holds `directory`."""
    try:
        _get(f"repos/{repository}/contents/{directory}?ref={urllib.parse.quote(ref)}")
    except urllib.error.HTTPError as error:
        if error.code == 404:
            return False
        raise
    return True


def assets(repository: str, tag: str) -> list[str]:
    """The download URLs of the assets of one release."""
    release = _get(f"repos/{repository}/releases/tags/{urllib.parse.quote(tag, safe='')}")
    return [asset["browser_download_url"] for asset in release["assets"]]


def placed(root: Path = ROOT) -> set[str]:
    """The asset URLs that the sources pin as archives or declare unread."""
    config = tomllib.loads((root / SOURCES).read_text(encoding="utf-8"))
    pinned = {entry["url"] for entry in config.get("archives", {}).values() if "url" in entry}
    return pinned | set(config.get("unread_assets", {}))


def unplaced(found: Mapping[tuple[str, str], Iterable[str]], known: Set[str]) -> list[str]:
    """One line for each asset of a pinned release that is neither pinned nor declared unread."""
    return [
        f"{repository}: {pinned} has the asset {url}, which {SOURCES} neither pins in archives "
        "nor declares in unread_assets"
        for (repository, pinned), urls in sorted(found.items())
        for url in sorted(set(urls) - known)
    ]


def releases(repository: str) -> list[Release]:
    """The published releases of a repository on GitHub, in API order."""
    published: list[Release] = []
    for page in range(1, MAX_RELEASE_PAGES + 1):
        # The path is built here, not read from the Link header, so the token reaches only the API.
        try:
            entries = _get(f"repos/{repository}/releases?per_page={PER_PAGE}&page={page}")
        except urllib.error.HTTPError as error:
            # The API answers 422 for a page past the results that it lists.
            if error.code != 422 or page == 1:
                raise
            break
        published.extend(
            Release(entry["tag_name"], entry["published_at"], entry["prerelease"])
            for entry in entries
            if not entry["draft"] and entry["published_at"]
        )
        # A short page is the last one; it counts the entries before the filter drops any.
        if len(entries) < PER_PAGE:
            return published
    raise LookupError(
        f"{repository}: every page of releases that the API serves is full, "
        "so older releases may be missing"
    )


def newer(pinned: str, published: list[Release]) -> list[Release]:
    """The releases of the pin's line published after the pin, newest first."""
    # A stable pin ignores pre-releases, since its line moves only on stable releases.
    line = line_of(pinned)
    same = [release for release in published if line_of(release.tag) == line]
    pin = next((release for release in same if release.tag == pinned), None)
    if pin is None:
        raise LookupError(f"the pinned release {pinned} is not among the published releases")
    return sorted(
        (
            release
            for release in same
            if release.published > pin.published and (pin.prerelease or not release.prerelease)
        ),
        key=lambda release: release.published,
        reverse=True,
    )


def report(found: dict[tuple[str, str], list[Release]]) -> list[str]:
    """One line for each pin: up to date, or the newer releases of its line."""
    lines = []
    for (repository, pinned), later in sorted(found.items()):
        if later:
            tags = ", ".join(f"{release.tag} ({release.published[:10]})" for release in later)
            lines.append(f"{repository}: {pinned} is pinned; newer: {tags}")
        else:
            lines.append(f"{repository}: {pinned} is the latest release of its line")
    return lines


def next_fork(found: dict[tuple[str, str], list[Release]]) -> list[str]:
    """One line for each place on GitHub that holds the tests of the next fork."""
    # The places are the default branch, and the newest release of the pinned stable line.
    repository, directory = NEXT_FORK
    refs = [_get(f"repos/{repository}")["default_branch"]]
    for (name, pinned), later in found.items():
        if name == repository and not line_of(pinned).startswith("tests-"):
            refs.append(later[0].tag if later else pinned)
    return [
        f"{repository}: {ref} holds {directory}, so the rules of that fork are due"
        for ref in refs
        if holds(repository, ref, directory)
    ]


def main() -> int:
    """Print the state of each pin, and fail on a newer release, an unplaced asset or the fork."""
    cache: dict[str, list[Release]] = {}
    found = {}
    downloads = {}
    for repository, pinned in pins():
        if repository not in cache:
            cache[repository] = releases(repository)
        published = cache[repository]
        found[(repository, pinned)] = newer(pinned, published)
        downloads[(repository, pinned)] = assets(repository, pinned)
    lines = unplaced(downloads, placed()) + next_fork(found)
    for line in report(found) + lines:
        print(line)
    return 1 if any(found.values()) or lines else 0


if __name__ == "__main__":
    sys.exit(main())
