"""Tests of `fetch_archives.py` on small archives in a temporary directory."""

import hashlib
import io
import os
import re
import stat
import tarfile
import tempfile
import unittest
import urllib.error
import zipfile
from email.message import Message
from pathlib import Path
from typing import IO
from unittest import mock

import fetch_archives as fetch

MEMBERS = {
    "./fixtures/a/one.json": b"one",
    "./fixtures/a/two.json": b"two",
    "./fixtures/b/three.json": b"three",
}


def tar_gz(members: dict[str, bytes], links: dict[str, str] | None = None) -> bytes:
    """A gzip-compressed tar file with the regular files `members` and the symbolic `links`."""
    buffer = io.BytesIO()
    with tarfile.open(fileobj=buffer, mode="w:gz") as tar:
        for name, data in members.items():
            info = tarfile.TarInfo(name)
            info.size = len(data)
            tar.addfile(info, io.BytesIO(data))
        for name, target in (links or {}).items():
            info = tarfile.TarInfo(name)
            info.type = tarfile.SYMTYPE
            info.linkname = target
            tar.addfile(info)
    return buffer.getvalue()


def zip_file(members: dict[str, bytes], links: dict[str, str] | None = None) -> bytes:
    """A zip file with the regular files `members` and the symbolic `links`."""
    buffer = io.BytesIO()
    with zipfile.ZipFile(buffer, "w") as zipped:
        for name, data in members.items():
            zipped.writestr(name, data)
        for name, target in (links or {}).items():
            info = zipfile.ZipInfo(name)
            info.external_attr = 0o120777 << 16
            zipped.writestr(info, target)
    return buffer.getvalue()


class StopHalfway:
    """A text file whose writes keep half of their text and then fail."""

    def __init__(self, stream: IO[str]) -> None:
        self.stream = stream

    def __enter__(self) -> "StopHalfway":
        return self

    def __exit__(self, *exc_info: object) -> None:
        self.stream.close()

    def write(self, text: str) -> int:
        self.stream.write(text[: len(text) // 2])
        raise OSError("write interrupted")


class Fetch(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        self.cache = self.root / "cache"

    def tearDown(self):
        self.tmp.cleanup()

    def raises_exactly(self, message: str):
        """Expect an archive error whose message is exactly the text."""
        return self.assertRaisesRegex(fetch.ArchiveError, rf"\A{re.escape(message)}\Z")

    def archive(
        self, data: bytes, sha256: str | None = None, name: str = "served.tar.gz"
    ) -> "fetch.Archive":
        """An archive served from a local file, pinned to `sha256` or else to its own digest."""
        path = self.root / name
        path.write_bytes(data)
        digest = sha256 or hashlib.sha256(data).hexdigest()
        return fetch.Archive("vectors", path.as_uri(), len(data), digest)

    def test_download_checks_the_digest(self):
        data = tar_gz(MEMBERS)
        path = fetch.download(self.archive(data), self.cache)
        self.assertEqual(path.read_bytes(), data)

    def test_busy_host_recovers_and_the_cache_keeps_the_file(self):
        data = tar_gz(MEMBERS)
        archive = self.archive(data)
        busy = urllib.error.HTTPError(archive.url, 503, "Busy", Message(), io.BytesIO())
        with (
            mock.patch.object(
                fetch.urllib.request, "urlopen", side_effect=[busy, io.BytesIO(data)]
            ),
            mock.patch.object(fetch.time, "sleep") as sleep,
        ):
            self.assertEqual(fetch.download(archive, self.cache).read_bytes(), data)
            self.assertEqual(fetch.download(archive, self.cache).read_bytes(), data)
        sleep.assert_called_once_with(1)
        self.assertTrue(busy.closed)

    def test_busy_host_exhausts_the_retries(self):
        archive = self.archive(tar_gz(MEMBERS))
        errors = [
            urllib.error.HTTPError(archive.url, 503, "Busy", Message(), io.BytesIO())
            for _ in range(3)
        ]
        with (
            mock.patch.object(fetch.urllib.request, "urlopen", side_effect=errors),
            mock.patch.object(fetch.time, "sleep") as sleep,
            self.assertRaises(urllib.error.HTTPError) as caught,
        ):
            fetch.download(archive, self.cache)
        self.assertIs(caught.exception, errors[-1])
        self.assertEqual(sleep.call_args_list, [mock.call(1), mock.call(2)])
        self.assertEqual(list(self.cache.glob("*.gz")) + list(self.cache.glob("*.part")), [])

    def test_other_status_or_retry_after_reaches_the_caller_at_once(self):
        archive = self.archive(tar_gz(MEMBERS))
        later = Message()
        later["Retry-After"] = "60"
        for status, headers in [(404, Message()), (503, later)]:
            error = urllib.error.HTTPError(
                archive.url, status, "Unavailable", headers, io.BytesIO()
            )
            with (
                mock.patch.object(fetch.urllib.request, "urlopen", side_effect=[error]),
                mock.patch.object(fetch.time, "sleep") as sleep,
                self.assertRaises(urllib.error.HTTPError) as caught,
            ):
                fetch.download(archive, self.cache)
            self.assertIs(caught.exception, error)
            sleep.assert_not_called()

    def test_a_retry_still_checks_the_digest(self):
        archive = self.archive(b"right")
        busy = urllib.error.HTTPError(archive.url, 503, "Busy", Message(), io.BytesIO())
        with (
            mock.patch.object(
                fetch.urllib.request, "urlopen", side_effect=[busy, io.BytesIO(b"wrong")]
            ),
            mock.patch.object(fetch.time, "sleep"),
            self.assertRaises(fetch.ArchiveError),
        ):
            fetch.download(archive, self.cache)
        self.assertEqual(list(self.cache.glob("*.gz")) + list(self.cache.glob("*.part")), [])

    def test_a_stalled_connection_fails_with_a_message(self):
        archive = self.archive(tar_gz(MEMBERS))
        timeouts = []

        def urlopen(request, timeout):
            timeouts.append(timeout)
            raise urllib.error.URLError(TimeoutError())

        with (
            mock.patch.object(fetch.urllib.request, "urlopen", urlopen),
            self.raises_exactly(f"{archive.url}: no answer within {fetch.TIMEOUT} seconds"),
        ):
            fetch.download(archive, self.cache)
        self.assertEqual(timeouts, [fetch.TIMEOUT])

    def test_a_download_that_stalls_midway_fails_with_a_message(self):
        archive = self.archive(tar_gz(MEMBERS))

        class Stalled:
            def __enter__(self):
                return self

            def __exit__(self, *exception):
                return False

            def read(self, size):
                raise TimeoutError

        with (
            mock.patch.object(fetch.urllib.request, "urlopen", lambda request, timeout: Stalled()),
            self.raises_exactly(f"{archive.url}: no answer within {fetch.TIMEOUT} seconds"),
        ):
            fetch.download(archive, self.cache)
        self.assertEqual(list(self.cache.glob("*.part")), [])

    def test_a_failure_midway_leaves_no_part_file(self):
        archive = self.archive(tar_gz(MEMBERS))

        class Reset:
            def __enter__(self):
                return self

            def __exit__(self, *exception):
                return False

            def read(self, size):
                raise ConnectionResetError("reset by peer")

        with (
            mock.patch.object(fetch.urllib.request, "urlopen", lambda request, timeout: Reset()),
            self.assertRaises(ConnectionResetError),
        ):
            fetch.download(archive, self.cache)
        self.assertEqual(list(self.cache.glob("*.part")), [])

    def stop_index_write(self, index: Path):
        """Make each write of the index, or of a file beside it named after it, stop halfway."""
        open_path = Path.open

        def open_index(path: Path, mode: str = "r", *args, **kwargs):
            stream = open_path(path, mode, *args, **kwargs)
            beside = path.parent == index.parent and path.name.startswith(index.name)
            return StopHalfway(stream) if beside and "r" not in mode else stream

        return mock.patch.object(Path, "open", autospec=True, side_effect=open_index)

    def test_a_listing_write_that_stops_leaves_no_listing(self):
        archive = self.archive(tar_gz(MEMBERS))
        fetch.download(archive, self.cache)
        listing = self.cache / f"{archive.sha256}.members.json"
        before = set(self.cache.iterdir())

        with (
            self.stop_index_write(listing),
            self.assertRaisesRegex(OSError, r"\Awrite interrupted\Z"),
        ):
            fetch.members(archive, self.cache)

        self.assertFalse(listing.exists())
        self.assertEqual(set(self.cache.iterdir()), before)
        self.assertEqual(fetch.members(archive, self.cache), sorted(p[2:] for p in MEMBERS))

    def test_a_record_write_that_stops_keeps_the_previous_record(self):
        archive = self.archive(tar_gz(MEMBERS))
        target = fetch.unpack(archive, self.cache, ["fixtures/a"])
        record = target / fetch.UNPACKED
        before = record.read_bytes()

        with (
            self.stop_index_write(record),
            self.assertRaisesRegex(OSError, r"\Awrite interrupted\Z"),
        ):
            fetch.unpack(archive, self.cache, ["fixtures/b"])

        self.assertEqual(record.read_bytes(), before)
        self.assertEqual(set(target.iterdir()), {record, target / "fixtures"})
        fetch.unpack(archive, self.cache, ["fixtures/b"])
        self.assertEqual(fetch._read_names(record), ["fixtures/a", "fixtures/b"])

    def test_new_index_uses_umask_and_existing_record_keeps_its_mode(self):
        archive = self.archive(tar_gz(MEMBERS))
        listing = self.cache / f"{archive.sha256}.members.json"
        previous_umask = os.umask(0o027)
        try:
            fetch.members(archive, self.cache)
            target = fetch.unpack(archive, self.cache, ["fixtures/a"])
            record = target / fetch.UNPACKED
            self.assertEqual(stat.S_IMODE(listing.stat().st_mode), 0o640)
            self.assertEqual(stat.S_IMODE(record.stat().st_mode), 0o640)
            record.chmod(0o660)
            fetch.unpack(archive, self.cache, ["fixtures/b"])
            self.assertEqual(stat.S_IMODE(record.stat().st_mode), 0o660)
        finally:
            os.umask(previous_umask)

    def test_a_listing_that_is_not_a_list_of_strings_is_an_error(self):
        archive = self.archive(tar_gz(MEMBERS))
        listing = self.cache / f"{archive.sha256}.members.json"
        self.cache.mkdir()
        for text, found in (("{}", "{}"), ("[1]", "[1]")):
            with self.subTest(text=text):
                listing.write_text(text, encoding="utf-8")
                message = f"{listing}: expected a JSON list of strings, found {found}"
                with self.raises_exactly(message):
                    fetch.members(archive, self.cache)

    def test_a_record_that_is_not_a_list_of_strings_is_an_error(self):
        archive = self.archive(tar_gz(MEMBERS))
        record = self.cache / archive.sha256 / fetch.UNPACKED
        record.parent.mkdir(parents=True)
        for text, found in (("{}", "{}"), ("[1]", "[1]")):
            with self.subTest(text=text):
                record.write_text(text, encoding="utf-8")
                message = f"{record}: expected a JSON list of strings, found {found}"
                with self.raises_exactly(message):
                    fetch.unpack(archive, self.cache, ["fixtures"])

    def test_another_network_error_is_not_a_timeout(self):
        archive = self.archive(tar_gz(MEMBERS))
        error = urllib.error.URLError(ConnectionRefusedError())

        def urlopen(request, timeout):
            raise error

        with mock.patch.object(fetch.urllib.request, "urlopen", urlopen):
            with self.assertRaises(urllib.error.URLError) as caught:
                fetch.download(archive, self.cache)
        self.assertIs(caught.exception, error)

    def test_download_of_another_file_fails(self):
        with self.assertRaises(fetch.ArchiveError):
            fetch.download(self.archive(tar_gz(MEMBERS), "0" * 64), self.cache)
        self.assertEqual(list(self.cache.glob("*.gz")) + list(self.cache.glob("*.part")), [])

    def test_cached_copy_is_not_downloaded_again(self):
        archive = self.archive(tar_gz(MEMBERS))
        fetch.download(archive, self.cache)
        (self.root / "served.tar.gz").unlink()
        self.assertTrue(fetch.download(archive, self.cache).is_file())

    def test_single_file_keeps_its_suffix(self):
        data = b"e2\x00\x00\x00\x00\x00\x00"
        path = fetch.download(self.archive(data, name="served.era1"), self.cache)
        self.assertEqual(path.name, hashlib.sha256(data).hexdigest() + ".era1")
        self.assertEqual(path.read_bytes(), data)

    def test_single_file_has_nothing_to_unpack(self):
        archive = self.archive(b"e2", name="served.era1")
        with self.raises_exactly("vectors: a single file, which has no members to unpack"):
            fetch.unpack(archive, self.cache, ["fixtures"])

    def test_unpack_only_the_paths_asked(self):
        archive = self.archive(tar_gz(MEMBERS))
        target = fetch.unpack(archive, self.cache, ["fixtures/a"])
        self.assertEqual((target / "fixtures/a/two.json").read_bytes(), b"two")
        self.assertFalse((target / "fixtures/b").exists())
        target = fetch.unpack(archive, self.cache, ["fixtures/b/three.json"])
        self.assertEqual((target / "fixtures/b/three.json").read_bytes(), b"three")

    def test_unpacked_paths_are_not_read_again(self):
        for suffix, pack in ((".tar.gz", tar_gz), (".zip", zip_file)):
            with self.subTest(suffix=suffix):
                archive = self.archive(pack(MEMBERS), name="served" + suffix)
                fetch.unpack(archive, self.cache, ["fixtures"])
                (self.cache / (archive.sha256 + suffix)).unlink()
                (self.root / ("served" + suffix)).unlink()
                target = fetch.unpack(archive, self.cache, ["fixtures/a"])
                self.assertEqual((target / "fixtures/a/one.json").read_bytes(), b"one")

    def test_members_are_listed_once(self):
        archive = self.archive(tar_gz(MEMBERS, {"fixtures/a/link": "one.json"}))
        expected = ["fixtures/a/one.json", "fixtures/a/two.json", "fixtures/b/three.json"]
        self.assertEqual(fetch.members(archive, self.cache), expected)
        (self.cache / f"{archive.sha256}.tar.gz").unlink()
        (self.root / "served.tar.gz").unlink()
        self.assertEqual(fetch.members(archive, self.cache), expected)

    def test_path_without_member_fails(self):
        with self.raises_exactly("vectors: no member under fixtures/c"):
            fetch.unpack(self.archive(tar_gz(MEMBERS)), self.cache, ["fixtures/c"])

    def test_missing_child_of_unpacked_directory_fails(self):
        for suffix, pack in ((".tar.gz", tar_gz), (".zip", zip_file)):
            with self.subTest(suffix=suffix):
                archive = self.archive(pack(MEMBERS), name="served" + suffix)
                fetch.unpack(archive, self.cache, ["fixtures"])
                with self.raises_exactly("vectors: no member under fixtures/c"):
                    fetch.unpack(archive, self.cache, ["fixtures/a", "fixtures/c"])

    def test_unpacked_children_match_every_name_exactly(self):
        archive = self.archive(tar_gz(MEMBERS))
        fetch.unpack(archive, self.cache, ["fixtures"])
        for path in (
            "fixtures/a/ONE.json",
            "fixtures/A/one.json",
            "fixtures/missing/one.json",
            "fixtures/a/one.json/child",
        ):
            with self.subTest(path=path), self.raises_exactly(f"vectors: no member under {path}"):
                fetch.unpack(archive, self.cache, [path])

    def test_an_absent_cached_directory_is_unpacked_again(self):
        archive = self.archive(tar_gz(MEMBERS))
        target = fetch.unpack(archive, self.cache, ["fixtures/b"])
        child = target / "fixtures/b/three.json"
        child.unlink()
        child.parent.rmdir()
        fetch.unpack(archive, self.cache, ["fixtures/b/three.json"])
        self.assertEqual(child.read_bytes(), b"three")

    def test_paths_with_members_are_kept_when_another_path_fails(self):
        archive = self.archive(tar_gz(MEMBERS))
        with self.raises_exactly("vectors: no member under fixtures/c"):
            fetch.unpack(archive, self.cache, ["fixtures/a", "fixtures/c"])
        (self.cache / f"{archive.sha256}.tar.gz").unlink()
        (self.root / "served.tar.gz").unlink()
        target = fetch.unpack(archive, self.cache, ["fixtures/a"])
        self.assertEqual((target / "fixtures/a/two.json").read_bytes(), b"two")

    def test_path_outside_the_archive_fails(self):
        for path in ("../fixtures", "/fixtures", "", "."):
            with self.subTest(path=path), self.assertRaises(fetch.ArchiveError):
                fetch.unpack(self.archive(tar_gz(MEMBERS)), self.cache, [path])

    def test_member_that_leaves_the_directory_fails(self):
        archive = self.archive(tar_gz({"fixtures/../../escape": b"x"}))
        with self.raises_exactly("vectors: unsafe member fixtures/../../escape"):
            fetch.unpack(archive, self.cache, ["fixtures"])
        self.assertFalse((self.root / "escape").exists())

    def test_link_fails(self):
        archive = self.archive(tar_gz(MEMBERS, {"fixtures/a/link": "/etc/passwd"}))
        with self.raises_exactly("vectors: fixtures/a/link is not a file or a directory"):
            fetch.unpack(archive, self.cache, ["fixtures/a"])

    def test_zip(self):
        archive = self.archive(zip_file(MEMBERS), name="served.zip")
        expected = ["fixtures/a/one.json", "fixtures/a/two.json", "fixtures/b/three.json"]
        self.assertEqual(fetch.members(archive, self.cache), expected)
        target = fetch.unpack(archive, self.cache, ["fixtures/a"])
        self.assertEqual((target / "fixtures/a/two.json").read_bytes(), b"two")
        self.assertFalse((target / "fixtures/b").exists())
        self.assertTrue((self.cache / f"{archive.sha256}.zip").is_file())

    def test_zip_member_that_leaves_the_directory_fails(self):
        archive = self.archive(zip_file({"fixtures/../../escape": b"x"}), name="served.zip")
        with self.raises_exactly("vectors: unsafe member fixtures/../../escape"):
            fetch.unpack(archive, self.cache, ["fixtures"])
        self.assertFalse((self.root / "escape").exists())

    def test_zip_link_fails(self):
        archive = self.archive(
            zip_file(MEMBERS, {"fixtures/a/link": "/etc/passwd"}), name="served.zip"
        )
        with self.raises_exactly("vectors: fixtures/a/link is not a file or a directory"):
            fetch.unpack(archive, self.cache, ["fixtures/a"])


if __name__ == "__main__":
    unittest.main()
