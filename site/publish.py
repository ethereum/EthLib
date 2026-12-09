"""Place each build of the site in the published site, which holds every branch and preview."""

import argparse
import json
import os
import re
import shutil
from dataclasses import asdict, dataclass
from datetime import UTC, datetime
from pathlib import Path

# The branches with a site of their own, and the directory of each from the root.
BRANCHES = {"master": "", "pq": "branch/pq/"}
# The directories of the root that are not part of the site of master.
RESERVED = {"branch", "pr", "versions.json"}
# GitHub Pages serves at most 1 GB; the oldest previews go first above this.
BUDGET = 950 * 1024 * 1024
# A build comes from code that a pull request controls, so each value it gives has a fixed form.
PAGE_PATH = re.compile(r"[A-Za-z0-9_]+(?:/[A-Za-z0-9_]+)*/")
DIGEST = re.compile(r"[0-9a-f]{16,64}")
SHA = re.compile(r"[0-9a-f]{40}")


@dataclass(frozen=True)
class Target:
    """Where one build of the site goes, and what it compares with."""

    version: str
    label: str
    kind: str
    path: str
    # The version that a preview falls back to, and that its build compares with.
    base: str | None

    def env(self, root: str, origin: str) -> dict[str, str]:
        """The variables of `site/build.sh` for this target."""
        out = {
            "SITE_BASE": f"{root}{self.path}",
            "PUBLIC_SITE_ROOT": root,
            "PUBLIC_SITE_VERSION": self.version,
            "SITE_BASE_URL": "",
        }
        if self.base is not None:
            out["SITE_BASE_URL"] = f"{origin}{root}{BRANCHES[self.base]}"
        return out


def target(event: str, branch: str, pr: str, base_ref: str) -> Target | None:
    """The target of a CI run: a branch with a site, or a pull request into one; else none."""
    if event == "pull_request" and pr:
        if not pr.isdecimal():
            raise SystemExit(f"A pull request has a number, not {pr!r}.")
        base = base_ref if base_ref in BRANCHES else "master"
        return Target(f"pr-{pr}", f"#{pr}", "pr", f"pr/{pr}/", base)
    if event == "push" and branch in BRANCHES:
        # A branch other than master shows what it changes against master.
        return Target(
            branch, branch, "branch", BRANCHES[branch], None if branch == "master" else "master"
        )
    return None


@dataclass(frozen=True)
class Version:
    """An entry of `versions.json`, which the version switcher of every page reads."""

    id: str
    label: str
    kind: str
    path: str
    sha: str
    date: str
    title: str = ""
    base: str | None = None


def size(path: Path) -> int:
    """The bytes of every file under a directory."""
    return sum(f.stat().st_size for f in path.rglob("*") if f.is_file())


def read_digests(site: Path) -> dict[str, str]:
    """The digest of each module page of a build, keyed by its path, from `pages.json`."""
    # A digest covers what a page shows, without the commit that it links to.
    digests = json.loads((site / "pages.json").read_text())
    if not isinstance(digests, dict) or not all(
        isinstance(path, str)
        and PAGE_PATH.fullmatch(path)
        and isinstance(digest, str)
        and DIGEST.fullmatch(digest)
        for path, digest in digests.items()
    ):
        raise SystemExit("The digests of the preview name a page outside it.")
    return digests


def prune(preview: Path, ours: dict[str, str], base: Path) -> int:
    """Remove from a preview each module page that its base shows the same; return how many."""
    # The root `404.html` sends a reader of a removed page to the page of the base.
    theirs = json.loads((base / "pages.json").read_text()) if (base / "pages.json").exists() else {}
    removed = 0
    for path, digest in ours.items():
        if theirs.get(path) != digest:
            continue
        (preview / path / "index.html").unlink(missing_ok=True)
        module = "EthLib." + path.rstrip("/").replace("/", ".")
        (preview / "symbols" / f"{module}.json").unlink(missing_ok=True)
        removed += 1
    # The directories that the removal left empty.
    for d in sorted(
        (p for p in preview.rglob("*") if p.is_dir()), key=lambda p: len(p.parts), reverse=True
    ):
        if not any(d.iterdir()):
            d.rmdir()
    return removed


def clear(pages: Path, path: str) -> None:
    """Remove the files of one version; the root keeps the directories of the others."""
    if path:
        shutil.rmtree(pages / path, ignore_errors=True)
        return
    for child in pages.iterdir():
        if child.name not in RESERVED:
            shutil.rmtree(child) if child.is_dir() else child.unlink()


def read_versions(pages: Path) -> list[Version]:
    """The versions that the published site holds."""
    file = pages / "versions.json"
    return [Version(**v) for v in json.loads(file.read_text())] if file.exists() else []


def write_versions(pages: Path, versions: list[Version]) -> None:
    """Write `versions.json`: the branches in the order of `BRANCHES`, then the newest previews."""
    order = list(BRANCHES)
    branches = sorted((v for v in versions if v.kind == "branch"), key=lambda v: order.index(v.id))
    previews = sorted((v for v in versions if v.kind == "pr"), key=lambda v: v.date, reverse=True)
    (pages / "versions.json").write_text(
        json.dumps([asdict(v) for v in branches + previews], indent=1)
    )


def read_build(site: Path) -> tuple[str, str]:
    """The commit of a build and its date, which may not be later than now."""
    build = json.loads((site / "build.json").read_text())
    sha, date = build.get("sha"), build.get("date")
    if not (isinstance(sha, str) and SHA.fullmatch(sha) and isinstance(date, str)):
        raise SystemExit("The build names no commit.")
    try:
        when = datetime.fromisoformat(date)
    except ValueError:
        raise SystemExit(f"The build has no date: {date!r}.") from None
    # A later date would keep a preview from ever going for the budget.
    if when.tzinfo is None or when > datetime.now(UTC):
        raise SystemExit(f"The date of the build is not a past time: {date!r}.")
    return sha, date


def publish(pages: Path, site: Path, t: Target, title: str) -> Version:
    """Put one build in the published site, and record it in `versions.json`."""
    if not t.path and RESERVED & {p.name for p in site.iterdir()}:
        raise SystemExit(f"The site of master may not have a top-level {sorted(RESERVED)}.")
    if any(p.is_symlink() for p in site.rglob("*")):
        raise SystemExit("The build has a symbolic link.")
    sha, date = read_build(site)
    preview = t.base is not None and t.kind == "pr"
    digests = read_digests(site) if preview else {}
    clear(pages, t.path)
    shutil.copytree(site, pages / t.path, dirs_exist_ok=True)
    if t.base is not None and preview:
        removed = prune(pages / t.path, digests, pages / BRANCHES[t.base])
        print(f"Pages that {t.base} shows the same, left out of the preview: {removed}.")
    version = Version(t.version, t.label, t.kind, t.path, sha, date, title, t.base)
    write_versions(pages, [v for v in read_versions(pages) if v.id != t.version] + [version])
    return version


def remove(pages: Path, version: str) -> None:
    """Remove one preview from the published site."""
    for v in read_versions(pages):
        if v.id == version:
            clear(pages, v.path)
    write_versions(pages, [v for v in read_versions(pages) if v.id != version])


def keep_within_budget(pages: Path, budget: int = BUDGET) -> list[str]:
    """Remove the oldest previews while the site is above the budget; return the removed ones."""
    removed = []
    previews = sorted((v for v in read_versions(pages) if v.kind == "pr"), key=lambda v: v.date)
    while size(pages) > budget and previews:
        oldest = previews.pop(0)
        remove(pages, oldest.id)
        removed.append(oldest.id)
    return removed


def main() -> None:
    """Print the target of a CI run, or place a build in the published site."""
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("target", help="print the variables of site/build.sh for this CI run")
    put = commands.add_parser("publish", help="put a build in the published site")
    put.add_argument("pages", type=Path, help="the published site, which this changes")
    put.add_argument("site", type=Path, help="the build")
    put.add_argument("--event", required=True)
    put.add_argument("--branch", default="")
    put.add_argument("--pr", default="")
    put.add_argument("--base-ref", default="")
    put.add_argument("--title", default="")
    drop = commands.add_parser("remove", help="remove a preview from the published site")
    drop.add_argument("pages", type=Path)
    drop.add_argument("version")
    args = parser.parse_args()
    if args.command == "target":
        # The variables that GitHub Actions sets for every run.
        env = os.environ
        t = target(
            env["GITHUB_EVENT_NAME"],
            env.get("GITHUB_REF_NAME", ""),
            env.get("PR_NUMBER", ""),
            env.get("GITHUB_BASE_REF", ""),
        )
        if t is None:
            return
        repo = env["GITHUB_REPOSITORY"].split("/")[1]
        for key, value in t.env(
            f"/{repo}/", f"https://{env['GITHUB_REPOSITORY_OWNER'].lower()}.github.io"
        ).items():
            print(f"{key}={value}")
        return
    if args.command == "remove":
        remove(args.pages, args.version)
        return
    t = target(args.event, args.branch, args.pr, args.base_ref)
    if t is None:
        print(f"No site goes with a {args.event} of {args.branch or args.pr}, so nothing changes.")
        return
    version = publish(args.pages, args.site, t, args.title)
    for gone in keep_within_budget(args.pages):
        print(f"Removed the preview {gone} to stay within the budget of GitHub Pages.")
    print(f"Published {version.id} at /{version.path}.")


if __name__ == "__main__":
    main()
