"""The beacon containers of EthLib against the ssz_static vectors of consensus-specs."""

import hashlib
from pathlib import Path

import pytest
from ruamel.yaml import YAML

import archives
from ethlib import consensus
from ethlib.errors import SszError
from ethlib.networking import snappy
from raising import raises, raises_shape

from .containers import CONTAINERS, FORKS, HEZE_PQ_DATA, PQ_DATA_SIZES, case_forks, holds_pq_data

FILES = Path(__file__).resolve().parents[4] / "tests" / "consensus" / "ssz_static"


def _cases() -> list[tuple[str, str, str, Path]]:
    """Every vendored case, as its preset, fork, container and directory."""
    cases = []
    for roots in sorted(FILES.rglob("roots.yaml")):
        case = roots.parent
        preset, fork, _, container = case.relative_to(FILES).parts[:4]
        cases.append((preset, fork, container, case))
    return cases


def test_digests():
    lines = (FILES / "SHA256SUMS").read_text().splitlines()
    entries = [line.split() for line in lines if not line.startswith("#")]
    assert len(entries) == sum(
        1 for path in FILES.rglob("*") if path.name != "SHA256SUMS" and path.is_file()
    )
    for digest, name in entries:
        assert hashlib.sha256((FILES / name).read_bytes()).hexdigest() == digest, name


def test_every_case_is_a_known_container():
    found = {container for _, _, container, _ in _cases()}
    assert found == set(CONTAINERS)


# The four containers of EIP-8483 hold PQ data in every case.
REGISTRATIONS = {
    "ValidatorPQRegistrationRequest",
    "ValidatorPQRegistration",
    "BuilderPQRegistrationRequest",
    "BuilderPQRegistration",
}

# The vendored Heze cases whose container can hold PQ data but whose lists are empty.
# Each is a preset, a container and a suite.
WITHOUT_PQ_DATA = {
    ("minimal", container, "ssz_nil") for container in HEZE_PQ_DATA - REGISTRATIONS
} | {("minimal", "SignedExecutionPayloadEnvelope", "ssz_random_chaos")}


def _holds_pq_data(preset: str, fork: str, container: str, case: Path) -> bool:
    """Whether a vendored case holds PQ data of the pinned sizes, which EthLib cannot decode yet."""
    suite = case.parent.name
    return (
        holds_pq_data(fork, container, suite, case.name)
        and (preset, container, suite) not in WITHOUT_PQ_DATA
    )


def _params(
    cases: list[tuple[str, str, str, Path]], failure: type[Exception]
) -> list[pytest.ParameterSet]:
    """The cases, each Heze case that holds PQ data marked to fail with the exception."""
    mark = pytest.mark.xfail(raises=failure, strict=True, reason=PQ_DATA_SIZES)
    return [
        pytest.param(
            preset,
            fork,
            container,
            case,
            id=f"{preset}-{fork}-{container}-{case.relative_to(FILES).as_posix()}",
            marks=[mark] if _holds_pq_data(preset, fork, container, case) else [],
        )
        for preset, fork, container, case in cases
    ]


@pytest.mark.parametrize("preset, fork, container, case", _params(_cases(), SszError))
def test_case(preset, fork, container, case):
    _check(preset, fork, container, case)


def is_past_limit(case: Path) -> bool:
    """Whether a case of the suite of limits holds a list past its limit, as its meta file says."""
    if case.parent.name != "ssz_limit":
        return False
    return not YAML(typ="safe").load((case / "meta.yaml").read_text())["valid"]


def check_past_limit(preset: str, fork: str, container: str, case: Path) -> None:
    """Check that a case whose list holds one element past its limit fails to decode there."""
    data = snappy.decompress((case / "serialized.ssz_snappy").read_bytes())
    template = "input rejected: EthLib.Serialization.Ssz.Err.overLimit {n} {n}"
    with raises_shape(SszError, template) as info:
        consensus.ssz_static(preset, FORKS[fork], container, data)
    limit, count = (int(word) for word in str(info.value).split()[-2:])
    assert count == limit + 1


def _over_limit() -> list[tuple[str, str, str, Path]]:
    """Every vendored case of a list past its limit, as its preset, fork, container and case."""
    cases = []
    for meta in sorted(FILES.glob("*/*/ssz_static/*/ssz_limit/*/meta.yaml")):
        case = meta.parent
        if is_past_limit(case):
            preset, fork, _, container = case.relative_to(FILES).parts[:4]
            cases.append((preset, fork, container, case))
    return cases


# A case with PQ data fails to decode at the size of its PQ data, so the pattern of the limit fails.
@pytest.mark.parametrize("preset, fork, container, case", _params(_over_limit(), AssertionError))
def test_list_past_its_limit_does_not_decode(preset, fork, container, case):
    check_past_limit(preset, fork, container, case)


def _field(case: Path) -> str:
    """The list that a case of the suite of limits fills, from its name."""
    return case.name.removesuffix("_at_limit").removesuffix("_over_limit")


def test_every_list_at_its_limit_has_a_case_past_it():
    # The check past a limit reads both numbers from the error, so each list needs both cases.
    found = {(fork, container, _field(case)) for _, fork, container, case in _over_limit()}
    limited = {
        (fork, container, _field(case))
        for _, fork, container, case in _cases()
        if case.parent.name == "ssz_limit"
    }
    assert found == limited


def _check(preset, fork, container, case):
    """Decode a case in Lean, then compare its root and its bytes encoded again."""
    data = snappy.decompress((case / "serialized.ssz_snappy").read_bytes())
    root = YAML(typ="safe").load((case / "roots.yaml").read_text())["root"]
    got_root, encoded = consensus.ssz_static(preset, FORKS[fork], container, data)
    assert "0x" + got_root.hex() == root
    assert encoded == data


@pytest.mark.parametrize("container", CONTAINERS)
def test_no_container_outside_its_forks(container):
    first, dropped = CONTAINERS[container]
    forks = list(FORKS)
    end = len(forks) if dropped is None else forks.index(dropped)
    for fork in forks[: forks.index(first)] + forks[end:]:
        with raises(SszError, f"no container {container} at {FORKS[fork]}"):
            consensus.ssz_static("minimal", FORKS[fork], container, b"")


def test_every_fork_of_a_container_has_cases():
    found = {(fork, container) for _, fork, container, _ in _cases()}
    for container in CONTAINERS:
        for fork in case_forks(container):
            assert (fork, container) in found, (fork, container)


def test_truncated_bytes_are_rejected():
    # A withdrawal has a fixed size, so one byte less encodes no withdrawal.
    preset, fork, container, case = next(c for c in _cases() if c[2] == "Withdrawal")
    data = snappy.decompress((case / "serialized.ssz_snappy").read_bytes())
    with raises(SszError, "input rejected: EthLib.Serialization.Ssz.Err.scope 44 43"):
        consensus.ssz_static(preset, FORKS[fork], container, data[:-1])


def test_mainnet_state_reads_on_the_main_thread():
    # The Phase 0 mainnet state with every list empty, built field by field.
    # Each entry is the size of a fixed field, or None for a list.
    # A list is a 4-byte offset to the end of the fixed part.
    # Its 65,536 RANDAO mixes must read without a stack that grows with them.
    sizes = [
        8,
        32,
        8,
        16,
        112,
        8192 * 32,
        8192 * 32,
        None,
        72,
        None,
        8,
        None,
        None,
        65536 * 32,
        8192 * 8,
        None,
        None,
        1,
        40,
        40,
        40,
    ]
    end = sum(4 if size is None else size for size in sizes)
    data = b"".join(end.to_bytes(4, "little") if size is None else bytes(size) for size in sizes)
    _, encoded = consensus.ssz_static("mainnet", "phase0", "BeaconState", data)
    assert encoded == data


def test_unknown_container():
    with raises(SszError, "no container NoSuchContainer at fusaka"):
        consensus.ssz_static("minimal", "fusaka", "NoSuchContainer", b"")


@pytest.mark.parametrize(
    "container, size",
    [("ValidatorPQRegistrationRequest", 132), ("BuilderPQRegistrationRequest", 100)],
)
def test_pq_registration_request_size(container, size):
    # EIP-8483 gives each request the fixed size of the record of its predeploy contract.
    _, encoded = consensus.ssz_static("minimal", "hegota", container, bytes(size))
    assert encoded == bytes(size)
    with raises(SszError, f"input rejected: EthLib.Serialization.Ssz.Err.scope {size} {size - 1}"):
        consensus.ssz_static("minimal", "hegota", container, bytes(size - 1))


@pytest.mark.parametrize("container", ["InclusionList", "SignedInclusionList"])
def test_no_inclusion_list_at_hegota(container):
    # Heze does not hold the inclusion lists of EIP-7805.
    with raises(SszError, f"no container {container} at hegota"):
        consensus.ssz_static("minimal", "hegota", container, b"")


# The release archives that hold every case, one for each preset.
ARCHIVES = {
    "minimal": "consensus-specs/v1.7.0-beta.6/minimal",
    "mainnet": "consensus-specs/v1.7.0-beta.6/mainnet",
}


def _within(container: str, fork: str) -> bool:
    """Whether EthLib runs the cases of a container at a fork."""
    return container in CONTAINERS and fork in case_forks(container)


def _archive_cases() -> list[pytest.ParameterSet]:
    """Every case of the archives for a container that EthLib defines, when the cache is set."""
    if archives.CACHE is None:
        return []
    cases = []
    for preset, name in ARCHIVES.items():
        root = archives.unpack(name, *(f"tests/{preset}/{fork}/ssz_static" for fork in FORKS))
        base = root / "tests" / preset
        for fork in FORKS:
            for roots in sorted((base / fork / "ssz_static").glob("*/*/*/roots.yaml")):
                case = roots.parent
                container = case.relative_to(base / fork / "ssz_static").parts[0]
                if _within(container, fork):
                    marks = [pytest.mark.archive(name)]
                    # An archived case gives its value, which names its PQ data when it has some.
                    # Its bytes fail to decode, or decode to other values when the sizes fit.
                    # A case of the suite of limits gives no value, and its name says what it fills.
                    suite = case.parent.name
                    if suite == "ssz_limit":
                        held = holds_pq_data(fork, container, suite, case.name)
                    else:
                        held = fork == "heze" and "pq_data:" in (case / "value.yaml").read_text()
                    if held:
                        marks.append(
                            pytest.mark.xfail(
                                raises=(SszError, AssertionError), strict=True, reason=PQ_DATA_SIZES
                            )
                        )
                    cases.append(
                        pytest.param(
                            preset,
                            fork,
                            container,
                            case,
                            id=f"{preset}/{case.relative_to(base).as_posix()}",
                            marks=marks,
                        )
                    )
    # An empty list would skip the test in silence, so a wrong path in an archive fails here.
    if not cases:
        raise LookupError("the archives hold no ssz_static case of a known container")
    return cases


@archives.parametrize("preset, fork, container, case", _archive_cases)
def test_archive_case(preset, fork, container, case):
    _check(preset, fork, container, case)


@pytest.mark.parametrize(
    "preset",
    [pytest.param(preset, marks=pytest.mark.archive(name)) for preset, name in ARCHIVES.items()],
)
def test_vendored_cases_are_copies(preset):
    # Each vendored file is the file of the release, byte for byte.
    name = ARCHIVES[preset]
    root = archives.unpack(name, *(f"tests/{preset}/{fork}/ssz_static" for fork in FORKS))
    vendored = [path for path in (FILES / preset).rglob("*") if path.is_file()]
    assert vendored
    for path in vendored:
        assert path.read_bytes() == (root / "tests" / path.relative_to(FILES)).read_bytes(), path
