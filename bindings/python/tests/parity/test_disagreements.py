"""Check the listed disagreements and their pytest outcomes without an archive."""

import os
import shutil
import subprocess
import sys
from collections.abc import Callable, Mapping
from pathlib import Path

import pytest

import archives
from consensus import (
    test_beacon_api_publish as publish,
    test_gossip_validation as gossip,
    test_operations as operations,
    test_transition as transition,
)
from ethlib import consensus
from ethlib.networking import snappy
from json_values import as_object, load
from raising import raises

from . import harness

ENTRIES = archives.disagreement_entries()

# A legacy entry that gives every field right.
# Its command is written out in full, so that a change to the format of the command shows here.
ENTRY = {
    "suite": "legacytests",
    "case": "Constantinople/BlockchainTests/bcExample/example.json::example_Frontier",
    "group": "legacy_header",
    "reason": "a reason",
    "mismatch": "header accepted gas limit 9223372036854775808",
    "source": "a source",
    "class": "fixture-defect",
    "reproduce": 'pytest -m archive "bindings/python/tests/parity/test_legacy.py::test_case'
    '[legacy_header:Constantinople/BlockchainTests/bcExample/example.json::example_Frontier]"',
    "upstream": "As of 2026-11-11, there is no report upstream",
}

# Each change makes one field of the entry wrong, and None removes the field.
WRONG = {
    "command that names no case": {"reproduce": "pytest nonsense"},
    "command of another case": {
        "reproduce": ENTRY["reproduce"].replace("example_Frontier]", "example_Homestead]")
    },
    "command without the mark": {"reproduce": ENTRY["reproduce"].replace("-m archive ", "")},
    "legacy case without its group": {"group": None},
    "no reason": {"reason": None},
    "no mismatch": {"mismatch": None},
    "empty mismatch": {"mismatch": ""},
    "no source": {"source": None},
    "unknown class": {"class": "unknown"},
    "no state upstream": {"upstream": None},
    "state upstream without its date": {"upstream": "There is no report upstream"},
}


# Each entry takes the identifier of its case in the parity test of its suite.
@pytest.mark.parametrize(
    "entry",
    ENTRIES,
    ids=lambda entry: harness.case_id(entry["suite"], entry["case"], entry.get("group")),
)
def test_entry(entry: dict[str, str]) -> None:
    harness.check_entry(entry)


def test_right_entry() -> None:
    harness.check_entry(ENTRY)


@pytest.mark.parametrize("change", WRONG.values(), ids=WRONG.keys())
def test_wrong_entry(change: Mapping[str, str | None]) -> None:
    entry = {**ENTRY, **change}
    entry = {field: value for field, value in entry.items() if value is not None}
    # The check names the entry by its suite, case and group.
    key = (entry["suite"], entry["case"], entry.get("group"))
    with raises(AssertionError, str(key)):
        harness.check_entry(entry)


def test_report_counts_only_the_listed_failure(tmp_path: Path) -> None:
    """Check the pytest outcomes and the counts that the parity hooks record."""
    script = tmp_path / "test_outcomes.py"
    script.write_text(
        """
import pytest

from archives import MismatchError
from parity import harness
from parity.catalogue import Case

expected = "header accepted gas limit 9223372036854775808"
cases = [
    Case("legacytests", "", "Frontier", "legacy_header", f"case{i}", "case.json")
    for i in range(7)
]
listed = {(c.id, c.group): {"reason": "gas limit", "mismatch": expected} for c in cases[:5]}


def test_catalogue(record_property):
    record_property("parity catalogue", harness.catalogue(cases))


@pytest.mark.parametrize("outcome", range(7))
def test_case(outcome, monkeypatch, request, record_property):
    def run(root, case):
        if outcome == 0 or outcome == 6:
            raise MismatchError(expected)
        if outcome == 1:
            raise MismatchError(expected + "0")
        if outcome == 2:
            raise AssertionError(expected)
        if outcome == 3:
            raise RuntimeError("unexpected runner failure")
        # The listed case 4 and the unlisted case 5 both pass.

    monkeypatch.setattr(harness, "runner", lambda _: run)
    harness.run(None, cases[outcome], listed, request, record_property)
""",
        encoding="utf-8",
    )
    data = tmp_path / "data.json"
    result = subprocess.run(
        [sys.executable, "-m", "pytest", "-p", "conftest", "-p", "no:cacheprovider", "-q", "-rA"]
        + [str(script)],
        cwd=Path(__file__).resolve().parents[1],
        env={
            # The options of the outer run, such as -x, would change the outcomes of the inner run.
            **{key: value for key, value in os.environ.items() if key != "PYTEST_ADDOPTS"},
            "PYTEST_DISABLE_PLUGIN_AUTOLOAD": "1",
            "ETHLIB_PARITY_SHARD": "1/1",
            "ETHLIB_PARITY_DATA": str(data),
            "ETHLIB_PARITY_REPORT": "",
            "GITHUB_STEP_SUMMARY": "",
        },
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )
    assert result.returncode == pytest.ExitCode.TESTS_FAILED, (result.stdout, result.stderr)
    assert "unexpected runner failure" in result.stdout
    assert "XPASS(strict)" in result.stdout
    # Each line of the summary starts with an outcome and the identifier of the test.
    summary = {
        words[1].rpartition("::")[2]: words[0]
        for words in map(str.split, result.stdout.splitlines())
        if len(words) > 1 and "::test_case[" in words[1]
    }
    # Only the listed difference is a disagreement, and only an unlisted case may pass.
    assert summary == {
        "test_case[0]": "XFAIL",
        **{f"test_case[{outcome}]": "FAILED" for outcome in (1, 2, 3, 4, 6)},
        "test_case[5]": "PASSED",
    }
    assert as_object(load(data), "outcomes") == {
        "legacytests - Frontier legacy_header": {"disagreed": 1, "failed": 5, "passed": 1}
    }
    # All seven cases ran once, even though five failed.
    merge = Path(__file__).resolve().parents[4] / "scripts" / "merge_parity.py"
    subprocess.run([sys.executable, merge, tmp_path / "report.md", data], check=True)


# A valid Gloas block, which the tests below push one payload attestation past the limit.
# Five payload attestations in the block and five withdrawals in the state give the same error.
VALID_CASE = (
    gossip.FILES
    / "minimal/gloas/networking/gossip_beacon_block/pyspec_tests"
    / "gossip_beacon_block__valid_block"
)
LIMIT_ERROR = "input rejected: EthLib.Serialization.Ssz.Err.overLimit 4 5"


def _over_limit(signed: bytes) -> bytes:
    """The signed Gloas block with zero payload attestations added up to five."""
    # The block starts at byte 100, and its body at byte 84 of the block.
    body = 184
    # The last two offsets of the body start its payload attestations and its execution requests.
    start, end = (int.from_bytes(signed[body + at : body + at + 4], "little") for at in (328, 332))
    # A payload attestation holds 2 bytes of bits, 42 bytes of data and a signature of 96 bytes.
    added = 5 * 140 - (end - start)
    return (
        signed[: body + 332]
        + (end + added).to_bytes(4, "little")
        + signed[body + 336 : body + end]
        + bytes(added)
        + signed[body + end :]
    )


def _limit_case(tmp_path: Path) -> Path:
    """A copy of the valid case whose message holds five payload attestations."""
    case = shutil.copytree(VALID_CASE, tmp_path / "case")
    message = gossip.gossip_meta(case)["messages"][0]["message"]
    signed = _over_limit(gossip.read(case, message))
    (case / f"{message}.ssz_snappy").write_bytes(snappy.compress(signed))
    return case


@pytest.mark.parametrize("run", [gossip.run_case, publish.test_case], ids=["gossip", "publish"])
def test_bad_anchor(tmp_path: Path, run: Callable[[str, str, Path], None]) -> None:
    """An anchor with the same error as the message must fail the case."""
    case = _limit_case(tmp_path)
    meta = gossip.gossip_meta(case)
    anchor = meta["blocks"][0]["block"]
    message = meta["messages"][0]["message"]
    shutil.copyfile(case / f"{message}.ssz_snappy", case / f"{anchor}.ssz_snappy")
    with raises(consensus.ForkChoiceError, LIMIT_ERROR):
        run("minimal", "gloas", case)


@pytest.mark.parametrize("operation", [False, True], ids=["blocks", "operation"])
def test_bad_pre_state(tmp_path: Path, operation: bool) -> None:
    """A state with the same error as the block must fail the case."""
    meta = gossip.gossip_meta(VALID_CASE)
    signed = _over_limit(gossip.read(VALID_CASE, meta["messages"][0]["message"]))
    # The last variable field of this state is an empty list of 44-byte withdrawals.
    pre = gossip.read(VALID_CASE, "state") + bytes(44 * 5)
    (tmp_path / "pre.ssz_snappy").write_bytes(snappy.compress(pre))
    if operation:
        # The operation takes the unsigned block, after its offset and signature.
        (tmp_path / "block.ssz_snappy").write_bytes(snappy.compress(signed[100:]))
        with raises(consensus.TransitionError, LIMIT_ERROR):
            operations.run_case("minimal", "gloas", "parent_execution_payload", tmp_path)
    else:
        (tmp_path / "meta.yaml").write_text("blocks_count: 1\n", encoding="utf-8")
        (tmp_path / "blocks_0.ssz_snappy").write_bytes(snappy.compress(signed))
        with raises(consensus.TransitionError, LIMIT_ERROR):
            transition.run_case("minimal", "gloas", "sanity/blocks", tmp_path)


@pytest.mark.parametrize("run", [gossip.run_case, publish.test_case], ids=["gossip", "publish"])
def test_limit_in_one_of_two_messages(
    tmp_path: Path, run: Callable[[str, str, Path], None]
) -> None:
    """A decode error in a case of two messages names no message, so it is no mismatch."""
    case = _limit_case(tmp_path)
    # The same over-limit message twice: the error could come from either one.
    head, _, messages = (case / "meta.yaml").read_text(encoding="utf-8").partition("messages:\n")
    (case / "meta.yaml").write_text(f"{head}messages:\n{messages}{messages}", encoding="utf-8")
    with raises(consensus.ForkChoiceError, LIMIT_ERROR):
        run("minimal", "gloas", case)


def test_limit_in_one_of_two_blocks(tmp_path: Path) -> None:
    """A decode error in a case of two blocks names no block, so it is no mismatch."""
    meta = gossip.gossip_meta(VALID_CASE)
    signed = _over_limit(gossip.read(VALID_CASE, meta["messages"][0]["message"]))
    (tmp_path / "pre.ssz_snappy").write_bytes(snappy.compress(gossip.read(VALID_CASE, "state")))
    (tmp_path / "meta.yaml").write_text("blocks_count: 2\n", encoding="utf-8")
    for index in range(2):
        (tmp_path / f"blocks_{index}.ssz_snappy").write_bytes(snappy.compress(signed))
    # The table of rejections then names no constructor in the SSZ error.
    with raises(LookupError, f"no constructor of an EthLib error in the message {LIMIT_ERROR!r}"):
        transition.run_case("minimal", "gloas", "sanity/blocks", tmp_path)
