"""Header checks on the test networks that set a blob schedule of their own."""

from pathlib import Path

import pytest

import json_values
from ethlib import JsonValue
from ethlib.execution import blocks
from ethlib.serialization import rlp
from json_values import as_object, as_str, load
from raising import raises
from rlp_items import as_int

from .expected_errors import expected_message, fork_blob_schedule
from .test_blocks import _first_item

ARCHIVE = "execution-specs/tests@v21.0.3/fixtures"

# The networks of the release that run the rules of Amsterdam under a blob schedule of their own.
# Each sets its blob schedule from genesis, or from the time 15,000 that its name gives.
ACTIVATION = {
    "AmsterdamBPOIncrease": 0,
    "AmsterdamBPODecrease": 0,
    "AmsterdamToBPOIncreaseAtTime15k": 15_000,
    "AmsterdamToBPODecreaseAtTime15k": 15_000,
}
BLOB_SCHEDULE_NAME = {
    "AmsterdamBPOIncrease": "AmsterdamBPOIncrease",
    "AmsterdamBPODecrease": "AmsterdamBPODecrease",
    "AmsterdamToBPOIncreaseAtTime15k": "AmsterdamBPOIncrease",
    "AmsterdamToBPODecreaseAtTime15k": "AmsterdamBPODecrease",
}
DIRECTORIES = [
    "for_amsterdambpoincrease",
    "for_amsterdambpodecrease",
    "for_amsterdamtobpoincreaseattime15k",
    "for_amsterdamtobpodecreaseattime15k",
]
SOURCES = [f"fixtures/blockchain_tests/{d}" for d in DIRECTORIES]

# The fork whose rules every block of these networks follows.
FORK = "glamsterdam"
WRONG_EXCESS_BLOB_GAS = 202

_CASES = [
    as_object(case)
    for case in json_values.as_list(
        load(
            Path(__file__).resolve().parents[4]
            / "tests"
            / "execution"
            / "blocks"
            / "blob_schedules.json"
        )
    )
]


def _hex(value: str) -> bytes:
    return bytes.fromhex(value.removeprefix("0x"))


def blob_schedules(network: str, config: dict[str, JsonValue]) -> list[blocks.BlobSchedule]:
    """The blob schedule that a network sets itself, from the one of its fixture config."""
    entry = as_object(config, BLOB_SCHEDULE_NAME[network])
    return [
        (
            ACTIVATION[network],
            int(as_str(entry, "target"), 16),
            int(as_str(entry, "max"), 16),
            int(as_str(entry, "baseFeeUpdateFraction"), 16),
        )
    ]


@pytest.mark.parametrize(
    "case",
    _CASES,
    ids=[f"{c['network']}-{as_str(c, 'test').split('::')[-1][:60]}-{c['block']}" for c in _CASES],
)
def test_fixture_header(case: dict[str, JsonValue]) -> None:
    parent, header = bytes.fromhex(as_str(case, "parent")), bytes.fromhex(as_str(case, "header"))
    own = blob_schedules(as_str(case, "network"), as_object(case, "blobSchedule"))
    if case["exception"] is None:
        blocks.validate_header(FORK, FORK, parent, header, own)
        return
    message = _expected(as_str(case, "exception"), parent, header, own)
    with raises(blocks.BlockError, message) as error:
        blocks.validate_header(FORK, FORK, parent, header, own)
    assert error.value.code == WRONG_EXCESS_BLOB_GAS


def _expected(exception: str, parent: bytes, header: bytes, own: list[blocks.BlobSchedule]) -> str:
    """The message of the header error, under the last blob schedule of the network that applies."""
    timestamp = as_int(rlp.decode(header), 11)
    reached = [blob_schedule[1:] for blob_schedule in own if blob_schedule[0] <= timestamp]
    blob_schedule = reached[-1] if reached else fork_blob_schedule(FORK)
    return expected_message(exception, parent, header, blob_schedule, True)


def test_blob_schedule_decides_some_header() -> None:
    # Some valid header fails under the blob schedule of its fork alone,
    # so the cases test the blob schedule of the network.
    failed = 0
    for case in _CASES:
        if case["exception"] is None:
            try:
                blocks.validate_header(
                    FORK,
                    FORK,
                    bytes.fromhex(as_str(case, "parent")),
                    bytes.fromhex(as_str(case, "header")),
                )
            except blocks.BlockError as error:
                assert error.code == WRONG_EXCESS_BLOB_GAS
                failed += 1
    assert failed > 0


def test_cases_cover_each_network() -> None:
    assert {as_str(c, "network") for c in _CASES} == set(ACTIVATION)
    assert {c["exception"] for c in _CASES} == {None, "BlockException.INCORRECT_EXCESS_BLOB_GAS"}


@pytest.mark.parametrize(
    ("entry", "reason"),
    [
        ((0, 7, 6, 3338477), "targetAboveMax"),
        ((0, 0, 0, 3338477), "maxZero"),
        ((0, 1, 2, 0), "fractionZero"),
        ((0, 1, 2**47, 3338477), "maxBlobGasOverflow"),
    ],
)
def test_blob_schedule_out_of_bounds_rejected(
    entry: tuple[int, int, int, int], reason: str
) -> None:
    case = _CASES[0]
    with raises(
        blocks.BlockError,
        f"a blob schedule breaks a bound: EthLib.Base.BlobScheduleError.{reason}",
    ) as error:
        blocks.validate_header(
            FORK,
            FORK,
            bytes.fromhex(as_str(case, "parent")),
            bytes.fromhex(as_str(case, "header")),
            [entry],
        )
    assert error.value.code == 0


def test_later_blob_schedule_wins() -> None:
    # Of two blob schedules that a header has reached, the one listed last holds.
    case = next(
        c
        for c in _CASES
        if c["exception"] is None and as_str(c, "network") == "AmsterdamBPOIncrease"
    )
    parent, header = bytes.fromhex(as_str(case, "parent")), bytes.fromhex(as_str(case, "header"))
    own = blob_schedules(as_str(case, "network"), as_object(case, "blobSchedule"))
    blocks.validate_header(FORK, FORK, parent, header, [(0, 1, 2, 3338477)] + own)
    with raises(
        blocks.BlockError,
        "block invalid: wrongExcessBlobGas (expected := 184942592) (actual := 182321152)",
    ) as error:
        blocks.validate_header(FORK, FORK, parent, header, own + [(0, 1, 2, 3338477)])
    assert error.value.code == WRONG_EXCESS_BLOB_GAS


@pytest.mark.archive(ARCHIVE, *SOURCES)
@pytest.mark.parametrize("directory", DIRECTORIES)
def test_headers_of_every_fixture(archive: Path, directory: str) -> None:
    checked = 0
    for path in sorted((archive / "fixtures" / "blockchain_tests" / directory).rglob("*.json")):
        for name, fixture in as_object(load(path)).items():
            own = blob_schedules(
                as_str(fixture, "network"), as_object(fixture, "config", "blobSchedule")
            )
            genesis_hash = as_str(fixture, "genesisBlockHeader", "hash")
            headers = {genesis_hash: _first_item(_hex(as_str(fixture, "genesisRLP")))}
            for block in json_values.as_list(fixture, "blocks"):
                header = _first_item(_hex(as_str(block, "rlp")))
                exception = as_object(block).get("expectException")
                if exception is None or exception == "":
                    parent_hash = as_str(block, "blockHeader", "parentHash")
                    blocks.check_header(FORK, FORK, headers[parent_hash], header, own)
                    headers[as_str(block, "blockHeader", "hash")] = header
                    checked += 1
                    continue
                if exception != "BlockException.INCORRECT_EXCESS_BLOB_GAS":
                    # A transaction check of the block, which a header check does not see.
                    continue
                parent = headers["0x" + header[4:36].hex()]
                message = _expected(as_str(exception), parent, header, own)
                with raises(blocks.BlockError, message) as error:
                    blocks.check_header(FORK, FORK, parent, header, own)
                assert error.value.code == WRONG_EXCESS_BLOB_GAS, f"{path.name}::{name}"
    assert checked > 0
