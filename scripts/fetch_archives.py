"""Download the pinned archives and files of `tests/sources.toml`, and unpack parts of archives."""

import argparse
import contextlib
import fcntl  # POSIX only: the suites run on Linux and macOS, as CI does.
import functools
import hashlib
import json
import os
import shutil
import stat
import sys
import tarfile
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile
from dataclasses import dataclass
from pathlib import Path, PurePosixPath
from typing import Final

# The test of each wheel runs the suites, and so this module, on Python 3.10 too.
if sys.version_info >= (3, 11):
    import tomllib
else:
    import tomli as tomllib

ROOT = Path(__file__).resolve().parent.parent

SOURCES = "tests/sources.toml"
ENVIRONMENT = "ETHLIB_ARCHIVES"
CHUNK = 1 << 20
# The seconds that one socket operation may wait, so that a stalled host fails the run.
# It bounds each wait, not the whole transfer, which a slow link may need longer for.
TIMEOUT: Final = 60
UNPACKED = ".unpacked.json"


class ArchiveError(Exception):
    """An archive that is not the pinned one, or that cannot be unpacked safely."""


@dataclass(frozen=True)
class Archive:
    """One pinned archive or file."""

    name: str
    url: str
    size: int
    sha256: str


def load(root: Path = ROOT) -> dict[str, Archive]:
    """The archives that `tests/sources.toml` pins, by name."""
    config = tomllib.loads((root / SOURCES).read_text(encoding="utf-8"))
    return {
        name: Archive(name, entry["url"], entry["size"], entry["sha256"])
        for name, entry in config.get("archives", {}).items()
    }


@contextlib.contextmanager
def locked(cache: Path, archive: Archive):
    """Hold the lock of one archive in the cache, so that two processes do not write one file."""
    cache.mkdir(parents=True, exist_ok=True)
    with (cache / f"{archive.sha256}.lock").open("w", encoding="utf-8") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        try:
            yield
        finally:
            fcntl.flock(lock, fcntl.LOCK_UN)


def _digest(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(CHUNK), b""):
            h.update(chunk)
    return h.hexdigest()


def _is_zip(archive: Archive) -> bool:
    return archive.url.endswith(".zip")


def _is_tar(archive: Archive) -> bool:
    # A tar file may be compressed, as in `.tar.gz`, or not.
    return ".tar" in PurePosixPath(urllib.parse.urlparse(archive.url).path).name


def _suffix(archive: Archive) -> str:
    """The suffix of the cached file: `.zip`, `.tar.gz`, or that of a single pinned file."""
    if _is_zip(archive):
        return ".zip"
    if _is_tar(archive):
        return ".tar.gz"
    return PurePosixPath(urllib.parse.urlparse(archive.url).path).suffix


def _receive(archive: Archive, part: Path) -> tuple[int, str]:
    """Write the answer of the host to `part`, and return its size and digest."""
    h, size = hashlib.sha256(), 0
    # Some hosts, such as csrc.nist.gov, refuse the default user agent of urllib.
    request = urllib.request.Request(archive.url, headers={"User-Agent": "ethlib-fetch-archives"})
    try:
        with urllib.request.urlopen(request, timeout=TIMEOUT) as response, part.open("wb") as out:
            for chunk in iter(lambda: response.read(CHUNK), b""):
                size += len(chunk)
                if size > archive.size:
                    break
                h.update(chunk)
                out.write(chunk)
    except BaseException:
        # A partial file never stays, whatever interrupted the transfer.
        part.unlink(missing_ok=True)
        raise
    return size, h.hexdigest()


def _receive_with_retry(archive: Archive, part: Path) -> tuple[int, str]:
    """Give a busy host two chances to recover from HTTP 503."""
    # A host at its connection limit can refuse a whole batch of concurrent downloads.
    for delay in (1, 2):
        try:
            return _receive(archive, part)
        except urllib.error.HTTPError as error:
            # A 503 that names its own delay fails at once, never retrying sooner than asked.
            if error.code != 503 or error.headers.get("Retry-After") is not None:
                raise
            error.close()
        time.sleep(delay)
    return _receive(archive, part)


def _download(archive: Archive, cache: Path) -> Path:
    """The file `<sha256><suffix>` of the cache, checked against the pin."""
    path = cache / (archive.sha256 + _suffix(archive))
    if path.is_file() and path.stat().st_size == archive.size and _digest(path) == archive.sha256:
        return path
    part = path.with_suffix(".part")
    try:
        size, digest = _receive_with_retry(archive, part)
    except TimeoutError as error:
        raise ArchiveError(f"{archive.url}: no answer within {TIMEOUT} seconds") from error
    except urllib.error.URLError as error:
        # A timeout while connecting arrives wrapped, as the reason of a `URLError`.
        if not isinstance(error.reason, TimeoutError):
            raise
        raise ArchiveError(f"{archive.url}: no answer within {TIMEOUT} seconds") from error
    if size != archive.size or digest != archive.sha256:
        part.unlink()
        raise ArchiveError(
            f"{archive.url}: not the pinned archive {archive.name} "
            f"({archive.size} bytes, sha256 {archive.sha256})"
        )
    part.replace(path)
    return path


def download(archive: Archive, cache: Path) -> Path:
    """The archive file in the cache, downloaded first if it is missing or differs from the pin."""
    with locked(cache, archive):
        return _download(archive, cache)


def _member_path(name: str) -> PurePosixPath | None:
    """The path of a member, without a leading `./`, or `None` if it would leave the directory."""
    path = PurePosixPath(name)
    if path.is_absolute() or ".." in path.parts:
        return None
    return PurePosixPath(*[part for part in path.parts if part != "."])


def _prefixes_of(path: PurePosixPath, prefixes: set[PurePosixPath]) -> set[PurePosixPath]:
    """The prefixes that hold `path`: the path itself, or one of its parents."""
    return {ancestor for ancestor in (path, *path.parents) if ancestor in prefixes}


# The kinds of member that an archive holds.
FILE, DIRECTORY, OTHER = "file", "directory", "other"

# The type bits of a symbolic link, in the Unix mode that a zip member may carry.
_ZIP_LINK = 0o120000


def _entries(archive: Archive, source: Path):
    """Each member of the archive file: its name, its kind, and a function that opens it."""
    if not (_is_zip(archive) or _is_tar(archive)):
        raise ArchiveError(f"{archive.name}: a single file, which has no members to unpack")
    if _is_zip(archive):
        with zipfile.ZipFile(source) as zipped:
            for info in zipped.infolist():
                if info.is_dir():
                    kind = DIRECTORY
                elif (info.external_attr >> 16) & 0o170000 == _ZIP_LINK:
                    kind = OTHER
                else:
                    kind = FILE
                yield info.filename, kind, lambda info=info: zipped.open(info)
        return
    with tarfile.open(source, "r:*") as tar:
        for member in tar:
            kind = FILE if member.isfile() else DIRECTORY if member.isdir() else OTHER
            yield member.name, kind, lambda member=member: tar.extractfile(member)


def _read_names(path: Path) -> list[str]:
    """The list of strings of a cache file, or an error that names the file and what it holds."""
    data: object = json.loads(path.read_text(encoding="utf-8"))
    names: list[str] = []
    if isinstance(data, list):
        for name in data:
            if isinstance(name, str):
                names.append(name)
    if not isinstance(data, list) or len(names) != len(data):
        raise ArchiveError(f"{path}: expected a JSON list of strings, found {data!r}")
    return names


def _write_names(path: Path, names: list[str], *, indent: int | None = None) -> None:
    """Replace a cache index only once the new list has been written and closed."""
    # The caller holds the archive's lock, so no other process writes this staging file.
    # A file that a killed run left is removed first, so the new one takes the umask's mode.
    part = path.with_name(f"{path.name}.part")
    part.unlink(missing_ok=True)
    try:
        with part.open("x", encoding="utf-8") as out:
            json.dump(names, out, indent=indent)
        # The old in-place write kept the mode of an existing index, so the copy keeps it too.
        if path.exists():
            part.chmod(stat.S_IMODE(path.stat().st_mode))
        part.replace(path)
    except BaseException:
        part.unlink(missing_ok=True)
        raise


def members(archive: Archive, cache: Path) -> list[str]:
    """The paths of the archive's regular files, listed once and then kept in the cache."""
    listing = cache / f"{archive.sha256}.members.json"
    with locked(cache, archive):
        if listing.is_file():
            return _read_names(listing)
        source = _download(archive, cache)
        paths = (_member_path(name) for name, kind, _ in _entries(archive, source) if kind == FILE)
        names = sorted(path.as_posix() for path in paths if path is not None)
        _write_names(listing, names)
    return names


def _missing_paths(
    target: Path, prefixes: list[PurePosixPath], finished: set[PurePosixPath]
) -> set[PurePosixPath]:
    """The requested paths that still need a search of the archive."""

    @functools.cache
    def names(directory: PurePosixPath) -> set[str]:
        try:
            return set(os.listdir(target / directory))
        except (FileNotFoundError, NotADirectoryError):
            return set()

    def unpacked(path: PurePosixPath) -> bool:
        if path in finished:
            return (target / path).exists()
        parent = next((p for p in path.parents if p in finished), None)
        if parent is None:
            return False
        # Archive names distinguish case even when the file system does not.
        for name in path.relative_to(parent).parts:
            if name not in names(parent):
                return False
            parent /= name
        return True

    return {p for p in prefixes if not unpacked(p)}


def unpack(archive: Archive, cache: Path, paths: list[str]) -> Path:
    """The directory `<sha256>/` of the cache, with every member under `paths` unpacked."""
    # A path that matches no member is an error, so a suite cannot read an empty directory.
    # The archive comes from outside the repository.
    # So only regular files and directories are written.
    # A member whose path leaves the directory is refused.
    members = [_member_path(p) for p in paths]
    prefixes = [p for p in members if p is not None and p.parts]
    if not prefixes or len(prefixes) != len(members):
        raise ArchiveError(f"{archive.name}: give paths inside the archive, without '..'")
    target = cache / archive.sha256
    with locked(cache, archive):
        record = target / UNPACKED
        done = set(_read_names(record)) if record.is_file() else set()
        finished = {PurePosixPath(d) for d in done}
        missing = _missing_paths(target, prefixes, finished)
        if not missing:
            return target
        source = _download(archive, cache)
        matched = set()
        for name, kind, open_member in _entries(archive, source):
            path = _member_path(name)
            if path is None:
                if _prefixes_of(PurePosixPath(name), missing):
                    raise ArchiveError(f"{archive.name}: unsafe member {name}")
                continue
            holders = _prefixes_of(path, missing)
            if not holders:
                continue
            matched |= holders
            if kind == DIRECTORY:
                (target / path).mkdir(parents=True, exist_ok=True)
            elif kind == FILE:
                (target / path).parent.mkdir(parents=True, exist_ok=True)
                with open_member() as data, (target / path).open("wb") as out:
                    shutil.copyfileobj(data, out, CHUNK)
            else:
                raise ArchiveError(f"{archive.name}: {name} is not a file or a directory")
        # The pass read the whole archive, so each matched path is complete even when another fails.
        target.mkdir(parents=True, exist_ok=True)
        _write_names(record, sorted(done | {p.as_posix() for p in matched}), indent=1)
        if unmatched := sorted(p.as_posix() for p in missing - matched):
            raise ArchiveError(f"{archive.name}: no member under {', '.join(unmatched)}")
    return target


def cache_from_environment() -> Path | None:
    """The cache that `ETHLIB_ARCHIVES` names, or `None` if it is unset or empty."""
    value = os.environ.get(ENVIRONMENT, "")
    return Path(value) if value else None


def default_cache() -> Path:
    """The cache that `ETHLIB_ARCHIVES` names, or else `ethlib/archives` in the user's cache."""
    xdg = os.environ.get("XDG_CACHE_HOME", "")
    user = Path(xdg) if xdg else Path.home() / ".cache"
    return cache_from_environment() or user / "ethlib" / "archives"


def main() -> int:
    """List the archives, or download or unpack the named ones, and return the exit code."""
    parser = argparse.ArgumentParser(description=__doc__.strip().splitlines()[0])
    parser.add_argument("names", nargs="*", metavar="NAME", help="an archive of the table")
    parser.add_argument(
        "--cache",
        type=Path,
        default=default_cache(),
        help=f"the cache directory; the default is ${ENVIRONMENT}, or else "
        "~/.cache/ethlib/archives",
    )
    parser.add_argument(
        "--path",
        action="append",
        default=[],
        dest="paths",
        help="a file or directory to unpack, repeatable",
    )
    parser.add_argument("--list", action="store_true", help="list the pinned archives")
    args = parser.parse_args()

    archives = load()
    if args.list:
        for archive in archives.values():
            print(f"{archive.name}  {archive.size} bytes  {archive.url}")
        return 0
    for name in args.names:
        if name not in archives:
            parser.error(f"{name} is not an archive of {SOURCES}")
    try:
        for name in args.names:
            if args.paths:
                print(unpack(archives[name], args.cache, args.paths))
            else:
                print(download(archives[name], args.cache))
    except ArchiveError as error:
        print(error, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
