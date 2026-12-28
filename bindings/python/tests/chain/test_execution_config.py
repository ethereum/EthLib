"""The fork times and blob schedules of a client configuration file, per EIP-7840 and EIP-7892."""

import copy
from typing import Any

import pytest

from ethlib import chain
from raising import raises

# A chain of the rules of Paris from block 0, which takes its later forks from the file.
BASE: dict[str, Any] = {
    "chainId": 1,
    "depositContractAddress": bytes(20),
    "activations": [["paris", "block", 0]],
}

# The configuration of EIP-7892, "Execution layer configuration".
EXAMPLE: dict[str, Any] = {
    "blobSchedule": {
        "cancun": {"target": 3, "max": 6, "baseFeeUpdateFraction": 3338477},
        "prague": {"target": 6, "max": 9, "baseFeeUpdateFraction": 5007716},
        "osaka": {"target": 6, "max": 9, "baseFeeUpdateFraction": 5007716},
        "bpo1": {"target": 10, "max": 15, "baseFeeUpdateFraction": 8346193},
        "bpo2": {"target": 14, "max": 21, "baseFeeUpdateFraction": 11684671},
    },
    "cancunTime": 0,
    "pragueTime": 0,
    "osakaTime": 1747387400,
    "bpo1Time": 1757387400,
    "bpo2Time": 1767387784,
}

# The same chain in the shape of the other exports, each blob schedule with its fork.
CONFIG: dict[str, Any] = {
    **BASE,
    "activations": [
        ["paris", "block", 0],
        ["dencun", "time", 0],
        ["pectra", "time", 0],
        ["fusaka", "time", 1747387400],
        ["bpo1", "time", 1757387400],
        ["bpo2", "time", 1767387784],
    ],
    "blobSchedules": [
        ["dencun", "time", 0, 3, 6, 3338477],
        ["pectra", "time", 0, 6, 9, 5007716],
        ["fusaka", "time", 1747387400, 6, 9, 5007716],
        ["bpo1", "time", 1757387400, 10, 15, 8346193],
        ["bpo2", "time", 1767387784, 14, 21, 11684671],
    ],
}

# The last three fork times and the last blob schedule of Hegotá devnet-0.
# https://github.com/ethpandaops/hegota-devnets/blob/932e19dda3e72d6db196b9fec68432c4b2d73ff0/network-configs/devnet-0/metadata/genesis.json#L35-L47
BOGOTA_TIME = 1797254880
HEGOTA_FILE: dict[str, Any] = {
    "bpo2Time": 0,
    "amsterdamTime": 0,
    "bogotaTime": BOGOTA_TIME,
    "blobSchedule": {"bpo2": {"target": 14, "max": 21, "baseFeeUpdateFraction": 11684671}},
}
HEGOTA_CONFIG: dict[str, Any] = {
    **BASE,
    "activations": [
        ["paris", "block", 0],
        ["bpo2", "time", 0],
        ["glamsterdam", "time", 0],
        ["hegota", "time", BOGOTA_TIME],
    ],
    "blobSchedules": [["bpo2", "time", 0, 14, 21, 11684671]],
}

# The codes of the errors of the reader.
CONFIG_NOT_OBJECT = 1
BLOB_SCHEDULE_NOT_OBJECT = 2
FORK_TIME_INVALID = 3
BLOB_ENTRY_MALFORMED = 4
BLOB_ENTRY_OUT_OF_BOUNDS = 5
BLOB_ENTRY_WITHOUT_TIME = 6
FORKS_NOT_ORDERED = 7

PREFIX = "execution config: EthLib.Base.ChainConfig.File.Error."

# The prefix of the bound that a blob schedule breaks.
BLOB_SCHEDULE_ERROR = "EthLib.Base.BlobScheduleError."

# The fault of a malformed entry of Dencun.
MALFORMED = "blobEntryMalformed (EthLib.Base.Fork.dencun)"


def out_of_bounds(reason: str) -> str:
    """The fault of an entry of Dencun that breaks the bound of a blob schedule with this name."""
    return f"blobEntryOutOfBounds (EthLib.Base.Fork.dencun) ({BLOB_SCHEDULE_ERROR}{reason})"


def without(path: list[str]) -> dict[str, Any]:
    """The example with one key removed, given by its path."""
    config = copy.deepcopy(EXAMPLE)
    parent: dict[str, Any] = config
    for key in path[:-1]:
        parent = parent[key]
    del parent[path[-1]]
    return config


@pytest.mark.parametrize(
    ("timestamp", "blob_schedule"),
    [
        (0, (6, 9, 5007716)),
        (1747387400, (6, 9, 5007716)),
        (1760000000, (10, 15, 8346193)),
        (1767387784, (14, 21, 11684671)),
    ],
    ids=["genesis", "osaka", "bpo1", "bpo2"],
)
def test_example_blob_schedule(timestamp: int, blob_schedule: tuple[int, int, int]) -> None:
    """At each time the blob schedule is the entry of the latest fork that has activated."""
    assert chain.execution_blob_schedule(BASE, EXAMPLE, 0, timestamp) == blob_schedule


def test_missing_entry_inherits() -> None:
    """A fork with a time and no entry keeps the blob schedule of the fork before it."""
    config = without(["blobSchedule", "bpo2"])
    assert chain.execution_blob_schedule(BASE, config, 0, 1767387784) == (10, 15, 8346193)


def test_prague_without_entry_inherits() -> None:
    """A file that breaks the rule of EIP-7892 by giving Prague no entry runs it under Cancun's."""
    config: dict[str, Any] = {"blobSchedule": {"cancun": EXAMPLE["blobSchedule"]["cancun"]}}
    config |= {"cancunTime": 0, "pragueTime": 100}
    assert chain.execution_blob_schedule(BASE, config, 0, 200) == (3, 6, 3338477)


def test_amsterdam_time_read() -> None:
    """Amsterdam comes after BPO2, and keeps the blob schedule of BPO2 without an entry."""
    config = {**EXAMPLE, "amsterdamTime": 1793036568}
    assert chain.execution_blob_schedule(BASE, config, 0, 1793036568) == (14, 21, 11684671)
    with raises(chain.ChainError, f"{PREFIX}forksNotOrdered") as error:
        chain.execution_blob_schedule(BASE, {**EXAMPLE, "amsterdamTime": 1}, 0, 0)
    assert error.value.code == FORKS_NOT_ORDERED


def test_bogota_time_round_trip() -> None:
    """The writer gives Hegotá the key bogotaTime, and no entry for an inherited blob schedule."""
    # The writer reads its output back onto the block forks and checks the whole configuration.
    assert chain.write_execution_config(HEGOTA_CONFIG) == HEGOTA_FILE


def test_bogota_blob_schedule_round_trip() -> None:
    """A distinct blob schedule under bogota takes effect exactly at Hegotá."""
    # Give Hegotá its own entry, to tell it apart from the blob schedule inherited from BPO2.
    config = copy.deepcopy(HEGOTA_CONFIG)
    config["blobSchedules"].append(["hegota", "time", BOGOTA_TIME, 1, 2, 3])
    file = copy.deepcopy(HEGOTA_FILE)
    file["blobSchedule"]["bogota"] = {"target": 1, "max": 2, "baseFeeUpdateFraction": 3}
    assert chain.write_execution_config(config) == file
    assert chain.execution_blob_schedule(BASE, file, 0, BOGOTA_TIME - 1) == (14, 21, 11684671)
    assert chain.execution_blob_schedule(BASE, file, 0, BOGOTA_TIME) == (1, 2, 3)


def test_bogota_time_from_base() -> None:
    """An entry under bogota takes the time of Hegotá from the base when the file gives none."""
    base = {**BASE, "activations": [["paris", "block", 0], ["hegota", "time", BOGOTA_TIME]]}
    file = copy.deepcopy(HEGOTA_FILE)
    del file["bogotaTime"]
    file["blobSchedule"]["bogota"] = {"target": 1, "max": 2, "baseFeeUpdateFraction": 3}
    assert chain.execution_blob_schedule(base, file, 0, BOGOTA_TIME - 1) == (14, 21, 11684671)
    assert chain.execution_blob_schedule(base, file, 0, BOGOTA_TIME) == (1, 2, 3)


def test_bogota_time_replaces_base() -> None:
    """The bogotaTime of the file replaces the time of Hegotá in the base."""
    base = {**BASE, "activations": [["paris", "block", 0], ["hegota", "time", BOGOTA_TIME - 2]]}
    file = copy.deepcopy(HEGOTA_FILE)
    file["blobSchedule"]["bogota"] = {"target": 1, "max": 2, "baseFeeUpdateFraction": 3}
    assert chain.execution_blob_schedule(base, file, 0, BOGOTA_TIME - 1) == (14, 21, 11684671)
    assert chain.execution_blob_schedule(base, file, 0, BOGOTA_TIME) == (1, 2, 3)


@pytest.mark.parametrize(
    ("file", "code", "fault"),
    [
        ({"amsterdamTime": 1, "bogotaTime": 0}, FORKS_NOT_ORDERED, "forksNotOrdered"),
        ({"bogotaTime": 2**64}, FORK_TIME_INVALID, "forkTimeInvalid (EthLib.Base.Fork.hegota)"),
        (
            {"blobSchedule": {"bogota": {"target": 1, "max": 2, "baseFeeUpdateFraction": 3}}},
            BLOB_ENTRY_WITHOUT_TIME,
            "blobEntryWithoutTime (EthLib.Base.Fork.hegota)",
        ),
    ],
    ids=["before-amsterdam", "2^64", "entry-without-time"],
)
def test_bad_bogota_activation_refused(file: dict[str, object], code: int, fault: str) -> None:
    """The reader refuses a bad time of Hegotá, or an entry under bogota when Hegotá has no time."""
    with raises(chain.ChainError, f"{PREFIX}{fault}") as error:
        chain.execution_blob_schedule(BASE, file, 0, 0)
    assert error.value.code == code


def test_prague_time_from_base() -> None:
    """EIP-7892 requires times only after Prague, so the base may give the time of Prague."""
    base = {**BASE, "activations": [["paris", "block", 0], ["pectra", "time", 0]]}
    assert chain.execution_blob_schedule(base, without(["pragueTime"]), 0, 1) == (6, 9, 5007716)


def test_no_time_refused() -> None:
    """An entry whose fork has a time in neither the file nor the base is refused."""
    with raises(chain.ChainError, f"{PREFIX}blobEntryWithoutTime (EthLib.Base.Fork.pectra)") as e:
        chain.execution_blob_schedule(BASE, without(["pragueTime"]), 0, 0)
    assert e.value.code == BLOB_ENTRY_WITHOUT_TIME


@pytest.mark.parametrize(
    ("entry", "code", "fault"),
    [
        ({"target": 3, "max": 6}, BLOB_ENTRY_MALFORMED, MALFORMED),
        (
            {"target": "3", "max": 6, "baseFeeUpdateFraction": 1},
            BLOB_ENTRY_MALFORMED,
            MALFORMED,
        ),
        (
            {"target": 7, "max": 6, "baseFeeUpdateFraction": 1},
            BLOB_ENTRY_OUT_OF_BOUNDS,
            out_of_bounds("targetAboveMax"),
        ),
        (
            {"target": 0, "max": 0, "baseFeeUpdateFraction": 1},
            BLOB_ENTRY_OUT_OF_BOUNDS,
            out_of_bounds("maxZero"),
        ),
        (
            {"target": 3, "max": 6, "baseFeeUpdateFraction": 0},
            BLOB_ENTRY_OUT_OF_BOUNDS,
            out_of_bounds("fractionZero"),
        ),
        (
            {"target": 3, "max": 2**64, "baseFeeUpdateFraction": 1},
            BLOB_ENTRY_OUT_OF_BOUNDS,
            out_of_bounds("maxBlobGasOverflow"),
        ),
        (
            {"target": 3, "max": 2**47, "baseFeeUpdateFraction": 1},
            BLOB_ENTRY_OUT_OF_BOUNDS,
            out_of_bounds("maxBlobGasOverflow"),
        ),
    ],
    ids=[
        "no-fraction",
        "text",
        "target-above-max",
        "max-zero",
        "fraction-zero",
        "max-2^64",
        "max-blob-gas-2^64",
    ],
)
def test_bad_entry_refused(entry: dict[str, object], code: int, fault: str) -> None:
    """An entry without three natural numbers, or out of a blob schedule's bounds, is refused."""
    config = copy.deepcopy(EXAMPLE)
    config["blobSchedule"]["cancun"] = entry
    with raises(chain.ChainError, f"{PREFIX}{fault}") as error:
        chain.execution_blob_schedule(BASE, config, 0, 0)
    assert error.value.code == code


@pytest.mark.parametrize("time", ["1747387400", 2**64], ids=["text", "2^64"])
def test_fork_time_invalid_refused(time: object) -> None:
    """A time that is not a natural number below 2^64 is refused."""
    with raises(chain.ChainError, f"{PREFIX}forkTimeInvalid (EthLib.Base.Fork.fusaka)") as error:
        chain.execution_blob_schedule(BASE, {**EXAMPLE, "osakaTime": time}, 0, 0)
    assert error.value.code == FORK_TIME_INVALID


def test_blob_schedule_not_object_refused() -> None:
    """Blob schedules that are not an object are refused."""
    with raises(chain.ChainError, f"{PREFIX}blobScheduleNotObject") as error:
        chain.execution_blob_schedule(BASE, {**EXAMPLE, "blobSchedule": []}, 0, 0)
    assert error.value.code == BLOB_SCHEDULE_NOT_OBJECT


def test_file_not_object_refused() -> None:
    """A file that is not an object is refused."""
    with raises(chain.ChainError, f"{PREFIX}configNotObject") as error:
        # A wrong type on purpose: the test asserts the runtime rejection.
        chain.execution_blob_schedule(BASE, [], 0, 0)  # ty: ignore[invalid-argument-type]
    assert error.value.code == CONFIG_NOT_OBJECT


def test_times_out_of_order_refused() -> None:
    """Prague before Cancun breaks the order of the timeline."""
    with raises(chain.ChainError, f"{PREFIX}forksNotOrdered") as error:
        chain.execution_blob_schedule(BASE, {**EXAMPLE, "cancunTime": 100, "pragueTime": 5}, 0, 0)
    assert error.value.code == FORKS_NOT_ORDERED


def test_unknown_and_early_names_ignored() -> None:
    """An entry under a name that no fork has, or of Shanghai, is ignored."""
    config = copy.deepcopy(EXAMPLE)
    config["shanghaiTime"] = 0
    config["unknownTime"] = 2**64
    for name in ["shanghai", "unknown"]:
        config["blobSchedule"][name] = {"target": 1, "max": 2, "baseFeeUpdateFraction": 3}
    assert chain.execution_blob_schedule(BASE, config, 0, 0) == (6, 9, 5007716)
    assert chain.execution_blob_schedule(BASE, config, 0, 1767387784) == (14, 21, 11684671)


def test_write_gives_example() -> None:
    """Writing the chain of the example gives the file of the example."""
    assert chain.write_execution_config(CONFIG) == EXAMPLE


def test_write_refuses_what_a_file_cannot_hold() -> None:
    """A blob schedule without a fork has no name in a file, so the writer refuses the config."""
    config = {**CONFIG, "blobSchedules": [*CONFIG["blobSchedules"], ["time", 1800000000, 1, 2, 3]]}
    with raises(chain.ChainError, "config: a configuration file cannot hold it whole") as error:
        chain.write_execution_config(config)
    assert error.value.code == 0


def test_largest_blob_schedule_read() -> None:
    """The largest maximum whose blob gas, at 2^17 per blob, stays below 2^64 is read."""
    config = copy.deepcopy(EXAMPLE)
    config["blobSchedule"]["bpo2"] = {"target": 1, "max": 2**47 - 1, "baseFeeUpdateFraction": 1}
    assert chain.execution_blob_schedule(BASE, config, 0, 1767387784) == (1, 2**47 - 1, 1)


@pytest.mark.parametrize("maximum", [2**47, 2**64], ids=["blob-gas-2^64", "2^64"])
def test_export_blob_schedule_out_of_bounds_refused(maximum: int) -> None:
    """The reader of the other exports refuses the blob schedules that the file reader refuses."""
    config = {**CONFIG, "blobSchedules": [["bpo2", "time", 1767387784, 1, maximum, 1]]}
    with raises(
        chain.ChainError,
        "a blob schedule breaks a bound: EthLib.Base.BlobScheduleError.maxBlobGasOverflow",
    ) as error:
        chain.write_execution_config(config)
    assert error.value.code == 0
