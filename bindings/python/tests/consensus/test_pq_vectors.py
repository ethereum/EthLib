"""The PQ containers of EthLib against the static SSZ vectors of the consensus-specs pq branch."""

import hashlib
import inspect
from collections import Counter
from pathlib import Path

import pytest

import yaml_values
from ethlib import consensus
from ethlib.errors import SszError
from ethlib.networking import snappy
from json_values import as_object, as_str
from raising import raises

from . import pyspec_stark
from .test_ssz_static import check_past_limit, is_past_limit

FILES = Path(__file__).resolve().parents[4] / "tests" / "consensus" / "pq"

# The static SSZ suites of each preset: each holds one case of each of 48 containers of PQ.
# The mainnet preset keeps the random suite only.
SSZ_STATIC_SUITES = {
    "minimal": (
        "ssz_lengthy",
        "ssz_max",
        "ssz_nil",
        "ssz_one",
        "ssz_random",
        "ssz_random_chaos",
        "ssz_zero",
    ),
    "mainnet": ("ssz_random",),
}
SSZ_STATIC_CONTAINERS = 48

# The number of container fields whose cases of the suite `ssz_limit` the vectors keep, by preset.
SSZ_LIMIT_LISTS = {"minimal": 12, "mainnet": 0}


def _parts(case: Path) -> tuple[str, ...]:
    """The preset, the fork, the runner, the handler, the suite and the name of a case."""
    return case.relative_to(FILES).parts


def _preset(case: Path) -> str:
    """The preset of a case."""
    return _parts(case)[0]


def _handler(case: Path) -> str:
    """The handler of a case."""
    return _parts(case)[3]


def _name(case: Path) -> str:
    """The preset, the runner, the handler, the suite unless it is pyspec_tests, and the name."""
    preset, _, runner, handler, suite, name = _parts(case)
    return "/".join(
        part for part in (preset, runner, handler, suite, name) if part != "pyspec_tests"
    )


def _read(path: Path) -> bytes:
    """The decompressed bytes of a Snappy file."""
    return snappy.decompress(path.read_bytes())


def _case_dirs(runner: str, handler: str = "*") -> list[Path]:
    """The case directories of a runner, or of one of its handlers, in each preset."""
    return sorted(FILES.glob(f"*/pq/{runner}/{handler}/*/*"))


def _param(case: Path) -> pytest.ParameterSet:
    """A case by its name."""
    return pytest.param(case, id=_name(case))


def test_digests() -> None:
    lines = (FILES / "SHA256SUMS").read_text().splitlines()
    entries = [line.split() for line in lines if line and not line.startswith("#")]
    assert all(len(entry) == 2 for entry in entries)
    assert sorted(name for _, name in entries) == sorted(
        path.relative_to(FILES).as_posix()
        for path in FILES.rglob("*")
        if path.is_file() and path.name not in ("SHA256SUMS", "README.md")
    )
    for digest, name in entries:
        assert hashlib.sha256((FILES / name).read_bytes()).hexdigest() == digest, name


def test_case_counts() -> None:
    # An empty or a missing directory would pass the tests below in silence.
    # Only static SSZ cases decode at PQ without the state of the source.
    assert {_parts(case)[2] for case in _case_dirs("*")} == {"ssz_static"}
    # Each static SSZ suite of each container holds one case, except the suite of limits.
    for preset, suites in SSZ_STATIC_SUITES.items():
        cases = [case for case in _case_dirs("ssz_static") if _preset(case) == preset]
        # The suite of limits holds one case at the limit and one past it for each list it fills.
        limits = [case for case in cases if _parts(case)[4] == "ssz_limit"]
        ends = ("_at_limit", "_over_limit")
        lists = {
            (_handler(case), case.name.removesuffix(ends[0]).removesuffix(ends[1]))
            for case in limits
        }
        assert len(lists) == SSZ_LIMIT_LISTS[preset], preset
        assert sorted((_handler(case), case.name) for case in limits) == sorted(
            (handler, field + end) for handler, field in lists for end in ends
        ), preset
        cases = [case for case in cases if _parts(case)[4] != "ssz_limit"]
        containers = {_handler(case) for case in cases}
        assert len(containers) == SSZ_STATIC_CONTAINERS, preset
        pairs = Counter((_handler(case), _parts(case)[4]) for case in cases)
        assert pairs == dict.fromkeys(((c, s) for c in containers for s in suites), 1), preset


@pytest.mark.parametrize(
    "case", [_param(case) for case in _case_dirs("ssz_static") if not is_past_limit(case)]
)
def test_ssz_static(case: Path) -> None:
    # The container decodes, has the root of the case, and encodes back to the same bytes.
    data = _read(case / "serialized.ssz_snappy")
    root = as_str(as_object(yaml_values.load(case / "roots.yaml")), "root")
    got_root, encoded = consensus.ssz_static(_preset(case), "pq", _handler(case), data)
    assert "0x" + got_root.hex() == root
    assert encoded == data


@pytest.mark.parametrize(
    "case", [_param(case) for case in _case_dirs("ssz_static") if is_past_limit(case)]
)
def test_ssz_list_past_its_limit_does_not_decode(case: Path) -> None:
    check_past_limit(_preset(case), "pq", _handler(case), case)


# The containers of Heze that PQ drops, as the containers of the source at PQ show.
# A voluntary exit becomes an execution request.
# A block holds no sync aggregate, change of credentials or aggregate of payload votes.
# The state drops the registrations of Heze, and PQ has no light client.
DROPPED_AT_PQ = (
    "VoluntaryExit",
    "SignedVoluntaryExit",
    "SyncCommittee",
    "SyncAggregate",
    "SyncCommitteeMessage",
    "SyncCommitteeContribution",
    "ContributionAndProof",
    "SignedContributionAndProof",
    "SyncAggregatorSelectionData",
    "BLSToExecutionChange",
    "SignedBLSToExecutionChange",
    "PayloadAttestation",
    "IndexedPayloadAttestation",
    "ValidatorPQRegistration",
    "BuilderPQRegistration",
    "LightClientHeader",
    "LightClientBootstrap",
    "LightClientUpdate",
    "LightClientFinalityUpdate",
    "LightClientOptimisticUpdate",
)


@pytest.mark.parametrize("container", DROPPED_AT_PQ)
def test_no_container_dropped_at_pq(container: str) -> None:
    # No static SSZ case names the container at PQ.
    assert not any(_handler(case) == container for case in _case_dirs("ssz_static"))
    with raises(SszError, f"pq removes the container {container}"):
        consensus.ssz_static("minimal", "pq", container, b"")


# The four exports of `pyspec_stark`, each a stand-in form of the export of the package.
STAND_IN_EXPORTS = ("process_operation", "state_transitions", "fork_choice", "gossip_validation")


def test_no_module_of_the_package_calls_the_stand_in() -> None:
    # Only the extension built for the tests holds the stand-in exports, and only tests call them.
    package = Path(consensus.__file__).resolve().parents[1]
    modules = sorted(package.rglob("*.py"))
    assert modules
    for module in modules:
        assert "pyspec_stark" not in module.read_text(), module


@pytest.mark.parametrize("export", STAND_IN_EXPORTS)
def test_stand_in_takes_the_arguments_of_the_package(export: str) -> None:
    # Each stand-in form takes the arguments of the export of the package, in its order.
    expected = inspect.signature(getattr(consensus, export))
    assert inspect.signature(getattr(pyspec_stark, export)) == expected
