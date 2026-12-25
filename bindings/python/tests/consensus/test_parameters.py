"""The presets, configurations and parameters of EthLib against the files of consensus-specs."""

import hashlib
import re
from pathlib import Path

import pytest
from ruamel.yaml import YAML

from ethlib import JsonValue, consensus
from ethlib.errors import SszError
from json_values import as_object, typed
from raising import raises

# The files are the mainnet and minimal presets from Phase 0 to Heze, and the two configurations.
# They are byte-for-byte copies from ethereum/consensus-specs, at the pin of `tests/sources.toml`.
# They sit in `tests/consensus/parameters/`, whose `SHA256SUMS` fixes their digests.

FILES = Path(__file__).resolve().parents[4] / "tests" / "consensus" / "parameters"

PRESETS = ("mainnet", "minimal")

# The forks of the beacon chain up to Heze, in order, as consensus-specs names them.
FORKS = ("phase0", "altair", "bellatrix", "capella", "deneb", "electra", "fulu", "gloas", "heze")

# Each fork of the shared timeline from Phase 0 on, with the fork of the beacon chain in force.
TIMELINE = {
    "phase0": "phase0",
    "berlin": "phase0",
    "london": "phase0",
    "altair": "altair",
    "arrowGlacier": "altair",
    "grayGlacier": "altair",
    "bellatrix": "bellatrix",
    "paris": "bellatrix",
    "shapella": "capella",
    "dencun": "deneb",
    "pectra": "electra",
    "fusaka": "fulu",
    "bpo1": "fulu",
    "bpo2": "fulu",
    "glamsterdam": "gloas",
    "hegota": "heze",
}

# The preset values that a fork replaces.
# A replacement takes its fork's name as a suffix, such as INACTIVITY_PENALTY_QUOTIENT_ALTAIR.
# It sits in the preset file of that fork.
REPLACED = (
    "INACTIVITY_PENALTY_QUOTIENT",
    "MIN_SLASHING_PENALTY_QUOTIENT",
    "PROPORTIONAL_SLASHING_MULTIPLIER",
    "WHISTLEBLOWER_REWARD_QUOTIENT",
    "MAX_ATTESTER_SLASHINGS",
    "MAX_ATTESTATIONS",
)

# A suffixed preset value that is a new value, not a replacement.
# From Electra, it is the largest effective balance of a compounding validator.
# MIN_ACTIVATION_BALANCE takes the other role of MAX_EFFECTIVE_BALANCE.
NEW_WITH_SUFFIX = {"MAX_EFFECTIVE_BALANCE_ELECTRA"}

# Configuration values that EthLib does not hold in the configuration.
# The gossip message ID defines the two message domains as constants.
# The fork after Heze is Izar in the release, and PQ, with another fork version, in EthLib.
NOT_IN_CONFIG = {
    "MESSAGE_DOMAIN_INVALID_SNAPPY",
    "MESSAGE_DOMAIN_VALID_SNAPPY",
    "IZAR_FORK_VERSION",
    "IZAR_FORK_EPOCH",
}

# A comment that names an EIP alone heads the values of a feature fork, up to the next blank line.
# The minimal file may mark the header `[customized]`, as it does for its other changed values.
# The vendored files hold values of feature forks that no fork schedules, so EthLib leaves them out.
FEATURE_FORK_HEADER = re.compile(r"# (\[customized\] )?EIP\d+")

# Configuration values of PQ, which the files of the pinned release do not hold yet.
# The epoch is the far future epoch, so PQ is not scheduled.
# Mainnet and minimal share these values; they differ in the fork version and the committee cap.
_PQ_CONFIG_SHARED: dict[str, JsonValue] = {
    "PQ_FORK_EPOCH": "18446744073709551615",
    "AGGREGATION_CUTOFF_BPS": "4000",
    "AGGREGATE_DUE_BPS_PQ": "6000",
    "AGGREGATOR_DELAY_BPS": "500",
    "X_COMMITTEE_COUNTS": [],
    "ATTESTATION_SUBNET_COUNT_PQ": "16",
    "SUBNETS_PER_NODE_PQ": "1",
}
PQ_CONFIG: dict[str, dict[str, JsonValue]] = {
    "mainnet": _PQ_CONFIG_SHARED
    | {"PQ_FORK_VERSION": "0xe0000000", "X_MAX_COMMITTEE_COUNT_PER_SLOT": "16"},
    "minimal": _PQ_CONFIG_SHARED
    | {"PQ_FORK_VERSION": "0xe0000001", "X_MAX_COMMITTEE_COUNT_PER_SLOT": "4"},
}

# Preset values of PQ, which the pinned release does not hold yet either.
_PQ_PRESET_SHARED: dict[str, JsonValue] = {
    "MIN_ATTESTATION_INCLUSION_DELAY_PQ": "2",
    "MAX_STARK_PROOF_SIZE": "1048576",
    "MAX_ATTESTATIONS_PQ": "16",
    "MAX_VOLUNTARY_EXIT_REQUESTS_PER_PAYLOAD": "16",
}
PQ_PRESET: dict[str, dict[str, JsonValue]] = {
    "mainnet": _PQ_PRESET_SHARED
    | {
        "MAX_COMMITTEES_PER_SLOT_PQ": "16",
        "PTC_SIZE_PQ": "32",
    },
    "minimal": _PQ_PRESET_SHARED
    | {
        "MAX_COMMITTEES_PER_SLOT_PQ": "4",
        "PTC_SIZE_PQ": "8",
    },
}

# Configuration values that EthLib holds and the pinned files lack, with their values.
# The release v1.7.3 of consensus-specs adds the epoch of EIP-8560 to both files.
AFTER_RELEASE = {
    "ATTESTER_SLASHINGS_DISABLED_EPOCH": {"mainnet": "501248", "minimal": "18446744073709551615"},
}


def _after_release(name: str) -> dict[str, JsonValue]:
    """The values of a configuration that the pinned file lacks, as the file would write them."""
    return {key: values[name] for key, values in AFTER_RELEASE.items()}


def _load(relative: str) -> dict[str, JsonValue]:
    # The base loader reads every scalar as text, so hex keeps its length and its leading zeros.
    return as_object(typed(YAML(typ="base").load((FILES / relative).read_text(encoding="utf-8"))))


def _canonical(value):
    """A YAML value in the form that the exports give: an int, lowercase hex, or text."""
    if isinstance(value, list):
        return [_canonical(item) for item in value]
    if isinstance(value, dict):
        return {key: _canonical(item) for key, item in value.items()}
    if value.startswith("0x"):
        return value.lower()
    if value.isdigit():
        return int(value)
    return value


def _feature_fork_keys(relative: str) -> set[str]:
    """The keys of a file that sit under the header of a feature fork."""
    keys = set()
    in_feature_fork = False
    for line in (FILES / relative).read_text(encoding="utf-8").splitlines():
        if FEATURE_FORK_HEADER.fullmatch(line):
            in_feature_fork = True
        elif not line:
            in_feature_fork = False
        elif in_feature_fork and not line.startswith("#"):
            keys.add(line.partition(":")[0])
    return keys


def _preset_files(name: str) -> dict[str, dict[str, JsonValue]]:
    return {fork: _load(f"presets/{name}/{fork}.yaml") for fork in FORKS}


def test_files_match_their_digests() -> None:
    lines = (FILES / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
    listed = {}
    for line in lines:
        if not line.startswith("#"):
            digest, path = line.split("  ", 1)
            listed[path] = digest
    found = {p.relative_to(FILES).as_posix() for p in FILES.rglob("*.yaml")}
    assert set(listed) == found
    for path, digest in listed.items():
        assert hashlib.sha256((FILES / path).read_bytes()).hexdigest() == digest, path


@pytest.mark.parametrize("name", PRESETS)
def test_preset(name: str) -> None:
    expected = {}
    for values in _preset_files(name).values():
        expected.update(values)
    expected.update(PQ_PRESET[name])
    assert consensus.preset(name) == _canonical(expected)


@pytest.mark.parametrize("name", PRESETS)
def test_ptc_size_pq_fits_the_heze_committee(name: str) -> None:
    # The upgrade to PQ keeps a prefix of each fixed-width Heze committee, so it needs this bound.
    preset = consensus.preset(name)
    assert preset["PTC_SIZE_PQ"] <= preset["PTC_SIZE"]


@pytest.mark.parametrize("name", PRESETS)
def test_suffixes_are_known(name: str) -> None:
    # A suffixed value is either a replacement listed above or a new value.
    suffixes = tuple("_" + fork.upper() for fork in FORKS)
    suffixed = {
        key for values in _preset_files(name).values() for key in values if key.endswith(suffixes)
    }
    replacements = {key for key in suffixed if key.rsplit("_", 1)[0] in REPLACED}
    assert suffixed - replacements == NEW_WITH_SUFFIX


@pytest.mark.parametrize("name", PRESETS)
@pytest.mark.parametrize("fork", TIMELINE)
def test_parameters(name: str, fork: str) -> None:
    files = _preset_files(name)
    expected = {}
    for key in REPLACED:
        # The value in force is the one of the latest fork up to this one that names it.
        # Before the fork that adds a value, the value of that fork stands in.
        first = next(name for name in FORKS if key in files[name])
        expected[key] = files[first][key]
        later = FORKS[FORKS.index(first) + 1 :]
        for earlier in (f for f in later if FORKS.index(f) <= FORKS.index(TIMELINE[fork])):
            replacement = f"{key}_{earlier.upper()}"
            if replacement in files[earlier]:
                expected[key] = files[earlier][replacement]
    assert consensus.parameters(name, fork) == _canonical(expected)


@pytest.mark.parametrize("name", PRESETS)
def test_config(name: str) -> None:
    source = _load(f"configs/{name}.yaml")
    left_out = NOT_IN_CONFIG | _feature_fork_keys(f"configs/{name}.yaml")
    assert left_out <= set(source)
    expected = {key: value for key, value in source.items() if key not in left_out}
    assert not set(AFTER_RELEASE) & set(source)
    expected.update(PQ_CONFIG[name])
    expected.update(_after_release(name))
    assert consensus.config(name) == _canonical(expected)


# The configuration files of the two test networks, each at the pin of `tests/sources.toml`.
# Sepolia: eth-clients/sepolia at 7b1b9d9549787b6bbf538f943304c4cf84f7e39e, metadata/config.yaml.
# Hoodi: eth-clients/hoodi at 615af5e5c734f1515f1ee1b9f935220bb2601b50, metadata/config.yaml.
TESTS = FILES.parents[1]
NETWORKS = {
    "sepolia": TESTS / "execution" / "sepolia" / "config.yaml",
    "hoodi": TESTS / "consensus" / "hoodi" / "config.yaml",
}

# The values that a network file lacks, which keep their mainnet values in Lean.
# The values of the PQ fork, which no network file has yet, so each network takes mainnet's.
PQ_VALUES = {
    "AGGREGATE_DUE_BPS_PQ",
    "AGGREGATION_CUTOFF_BPS",
    "AGGREGATOR_DELAY_BPS",
    "ATTESTATION_SUBNET_COUNT_PQ",
    "PQ_FORK_EPOCH",
    "PQ_FORK_VERSION",
    "SUBNETS_PER_NODE_PQ",
    "UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY",
    "X_COMMITTEE_COUNTS",
    "X_MAX_COMMITTEE_COUNT_PER_SLOT",
}

NOT_IN_NETWORK = {
    "sepolia": {
        "HEZE_FORK_VERSION",
        "HEZE_FORK_EPOCH",
        "MIN_TRANSACTION_GAS",
        "CONFIRMATION_BYZANTINE_THRESHOLD",
    }
    | PQ_VALUES,
    "hoodi": {"HEZE_FORK_VERSION", "HEZE_FORK_EPOCH", "CONFIRMATION_BYZANTINE_THRESHOLD"}
    | PQ_VALUES,
}

# The values that a network file lacks, which Lean takes from the table of EIP-8560.
# EIP-8560 (section Activation and End, cited in Consensus/Config.lean) sets each epoch.
FROM_EIP = {
    "sepolia": {"ATTESTER_SLASHINGS_DISABLED_EPOCH": "373880"},
    "hoodi": {"ATTESTER_SLASHINGS_DISABLED_EPOCH": "148672"},
}

# The values that a network file derives from others, which the configuration in Lean leaves out.
DERIVED = {
    "SECONDS_PER_SLOT",
    "MIN_EPOCHS_FOR_BLOCK_REQUESTS",
    "ATTESTATION_SUBNET_PREFIX_BITS",
    "MAX_REQUEST_BLOB_SIDECARS",
    "MAX_REQUEST_BLOB_SIDECARS_ELECTRA",
    "MAX_REQUEST_DATA_COLUMN_SIDECARS",
}


def _network(name: str) -> dict[str, JsonValue]:
    return as_object(typed(YAML(typ="base").load(NETWORKS[name].read_text(encoding="utf-8"))))


@pytest.mark.parametrize("name", NETWORKS)
def test_network_config(name: str) -> None:
    """The configuration of a test network holds each value of its file, and mainnet the rest."""
    source = _network(name)
    mainnet = consensus.config("mainnet")
    held = consensus.config(name)
    assert NOT_IN_CONFIG & set(source) == {
        "MESSAGE_DOMAIN_INVALID_SNAPPY",
        "MESSAGE_DOMAIN_VALID_SNAPPY",
    }
    assert set(held) - set(source) == NOT_IN_NETWORK[name] | set(FROM_EIP[name])
    assert set(source) - set(held) - NOT_IN_CONFIG == DERIVED
    expected = {key: value for key, value in source.items() if key in held}
    assert {key: held[key] for key in expected} == _canonical(expected)
    assert {key: held[key] for key in NOT_IN_NETWORK[name]} == {
        key: mainnet[key] for key in NOT_IN_NETWORK[name]
    }
    assert {key: held[key] for key in FROM_EIP[name]} == _canonical(FROM_EIP[name])


@pytest.mark.parametrize("name", NETWORKS)
def test_network_derived_values(name: str) -> None:
    """Each derived value of a network file follows from the values in Lean."""
    source = _canonical(_network(name))
    held = consensus.config(name)
    preset = consensus.preset(name)
    assert source["SECONDS_PER_SLOT"] == held["SLOT_DURATION_MS"] // 1000
    assert source["MIN_EPOCHS_FOR_BLOCK_REQUESTS"] == (
        consensus.compute_min_epochs_for_block_requests("fusaka", name)
    )
    assert source["ATTESTATION_SUBNET_PREFIX_BITS"] == (
        (held["ATTESTATION_SUBNET_COUNT"] - 1).bit_length() + held["ATTESTATION_SUBNET_EXTRA_BITS"]
    )
    deneb = held["MAX_REQUEST_BLOCKS_DENEB"]
    assert source["MAX_REQUEST_BLOB_SIDECARS"] == deneb * held["MAX_BLOBS_PER_BLOCK"]
    assert source["MAX_REQUEST_BLOB_SIDECARS_ELECTRA"] == (
        deneb * held["MAX_BLOBS_PER_BLOCK_ELECTRA"]
    )
    assert source["MAX_REQUEST_DATA_COLUMN_SIDECARS"] == deneb * preset["NUMBER_OF_COLUMNS"]


def test_network_presets() -> None:
    """A test network uses the mainnet preset, as its file names it."""
    for name in NETWORKS:
        assert _network(name)["PRESET_BASE"] == "mainnet"
        assert consensus.preset(name) == consensus.preset("mainnet")


def test_values_are_typed() -> None:
    """An integer comes back as an int, even past 64 bits, and a byte string as hex."""
    config = consensus.config("mainnet")
    assert config["TERMINAL_TOTAL_DIFFICULTY"] == 58750000000000000000000
    assert config["SLOT_DURATION_MS"] == 12000
    assert config["GENESIS_FORK_VERSION"] == "0x00000000"
    assert config["PRESET_BASE"] == "mainnet"
    assert consensus.preset("minimal")["SLOTS_PER_EPOCH"] == 8


def test_unknown_names_are_rejected() -> None:
    with raises(ValueError, "no preset is named holesky"):
        consensus.preset("holesky")
    with raises(ValueError, "no configuration is named holesky"):
        consensus.config("holesky")
    with raises(ValueError, "frontier is not a fork of the beacon chain"):
        consensus.parameters("mainnet", "frontier")


def test_name_must_be_text() -> None:
    """A name given as bytes is not read, and fails with code 0."""
    with raises(consensus.ConsensusError, "expected a str") as error:
        # A wrong type on purpose: the test asserts the runtime rejection.
        consensus.preset(b"mainnet")  # ty: ignore[invalid-argument-type]
    assert error.value.code == 0


@pytest.mark.parametrize("epoch", [0, "0"])
def test_replacement_as_int_or_digits(epoch: int | str) -> None:
    """A 64-bit replacement reads the same from an int and from its digits."""
    root = bytes(32)
    expected = consensus.compute_fork_digest("mainnet", root, 0, {"ALTAIR_FORK_EPOCH": 0})
    assert (
        consensus.compute_fork_digest("mainnet", root, 0, {"ALTAIR_FORK_EPOCH": epoch}) == expected
    )
    assert expected != consensus.compute_fork_digest("mainnet", root, 0)


def test_replacement_out_of_range() -> None:
    """A 64-bit replacement of 2^64 does not fit, and fails with code 0."""
    field = "EthLib.Consensus.Config.ALTAIR_FORK_EPOCH"
    message = f"configuration: {field}: {2**64} does not fit in 64 bits"
    with raises(SszError, message) as error:
        consensus.compute_fork_digest("mainnet", bytes(32), 0, {"ALTAIR_FORK_EPOCH": 2**64})
    assert error.value.code == 0


# Fulu: a blob schedule has distinct epochs, none before Fulu, and limits of at most the bound.
# Mainnet starts Fulu at epoch 411392, and its preset bounds a block at 4096 blob commitments.
# The specification only recommends that the epochs ascend, so an order that descends is valid.

FULU = 411392

COMMITMENTS = 4096

BLOB_RULES = (
    "configuration: a blob schedule needs distinct epochs, each at least FULU_FORK_EPOCH, "
    "and limits of at most MAX_BLOB_COMMITMENTS_PER_BLOCK"
)


def _blobs(*entries: tuple[int, int]) -> dict[str, object]:
    return {"BLOB_SCHEDULE": [{"EPOCH": e, "MAX_BLOBS_PER_BLOCK": m} for e, m in entries]}


@pytest.mark.parametrize(
    "replacements",
    [
        pytest.param(_blobs(), id="empty"),
        pytest.param(_blobs((FULU, COMMITMENTS)), id="at-fulu-at-bound"),
        pytest.param(_blobs((FULU + 2, 21), (FULU + 1, 15)), id="descending"),
    ],
)
def test_blob_schedule_valid(replacements: dict[str, object]) -> None:
    """A blob schedule that meets the rules of Fulu is read."""
    consensus.compute_fork_digest("mainnet", bytes(32), FULU, replacements)


@pytest.mark.parametrize("epoch", [FULU, FULU + 1, FULU + 2])
def test_blob_schedule_order(epoch: int) -> None:
    """The order of a blob schedule with distinct epochs does not change the fork digest."""
    ascending = _blobs((FULU + 1, 15), (FULU + 2, 21))
    descending = _blobs((FULU + 2, 21), (FULU + 1, 15))
    expected = consensus.compute_fork_digest("mainnet", bytes(32), epoch, ascending)
    assert consensus.compute_fork_digest("mainnet", bytes(32), epoch, descending) == expected


@pytest.mark.parametrize(
    "replacements",
    [
        pytest.param(_blobs((FULU - 1, 15)), id="before-fulu"),
        pytest.param(_blobs((FULU, COMMITMENTS + 1)), id="over-bound"),
        pytest.param(_blobs((FULU + 1, 15), (FULU + 1, 15)), id="repeated-entry"),
        pytest.param(_blobs((FULU + 1, 15), (FULU + 2, 18), (FULU + 1, 21)), id="shared-epoch"),
        pytest.param({"FULU_FORK_EPOCH": 412673}, id="fulu-after-mainnet-entry"),
    ],
)
def test_blob_schedule_invalid(replacements: dict[str, object]) -> None:
    """A blob schedule that breaks a rule of Fulu fails with code 0."""
    with raises(SszError, BLOB_RULES) as error:
        consensus.compute_fork_digest("mainnet", bytes(32), FULU, replacements)
    assert error.value.code == 0


# Gloas: a gas limit schedule has distinct epochs, none before Gloas, here at epoch 500000.

GLOAS = 500000

GAS_RULES = (
    "configuration: a gas limit schedule needs distinct epochs, each at least GLOAS_FORK_EPOCH"
)


def _gas(*entries: tuple[int, int]) -> dict[str, object]:
    gas_limit_schedule = [{"EPOCH": e, "GAS_LIMIT": g} for e, g in entries]
    return {"GLOAS_FORK_EPOCH": GLOAS, "GAS_LIMIT_SCHEDULE": gas_limit_schedule}


@pytest.mark.parametrize(
    "replacements",
    [
        pytest.param(_gas(), id="empty"),
        pytest.param(_gas((GLOAS, 60_000_000), (GLOAS + 9, 90_000_000)), id="from-gloas"),
        pytest.param(_gas((GLOAS + 9, 90_000_000), (GLOAS, 60_000_000)), id="descending"),
    ],
)
def test_gas_limit_schedule_valid(replacements: dict[str, object]) -> None:
    """A gas limit schedule that meets the rules of Gloas is read."""
    consensus.compute_fork_digest("mainnet", bytes(32), FULU, replacements)


@pytest.mark.parametrize(
    "replacements",
    [
        pytest.param(_gas((GLOAS - 1, 60_000_000)), id="before-gloas"),
        pytest.param(_gas((GLOAS, 60_000_000), (GLOAS, 90_000_000)), id="shared-epoch"),
    ],
)
def test_gas_limit_schedule_invalid(replacements: dict[str, object]) -> None:
    """A gas limit schedule that breaks a rule of Gloas fails with code 0."""
    with raises(SszError, GAS_RULES) as error:
        consensus.compute_fork_digest("mainnet", bytes(32), FULU, replacements)
    assert error.value.code == 0


# PQ: an enabled rotation needs X_MAX_COMMITTEE_COUNT_PER_SLOT of at least 1.
# Each listed count is from 1 up to that most, which implies it; with no counts, 0 passes.

COMMITTEE_RULES = (
    "configuration: committee counts need distinct powers of two, each at most "
    "X_MAX_COMMITTEE_COUNT_PER_SLOT, itself at most MAX_COMMITTEES_PER_SLOT_PQ"
)


def test_committee_counts_empty_with_no_most() -> None:
    """With no committee counts, a most of 0 committees in a slot is read."""
    replacements = {"X_MAX_COMMITTEE_COUNT_PER_SLOT": 0, "X_COMMITTEE_COUNTS": []}
    expected = consensus.compute_fork_digest("mainnet", bytes(32), 0)
    assert consensus.compute_fork_digest("mainnet", bytes(32), 0, replacements) == expected


@pytest.mark.parametrize(
    ("most", "counts"),
    [
        pytest.param(0, [1], id="no-most-one-count"),
        pytest.param(0, [2, 1], id="no-most-two-counts"),
        pytest.param(2, [4], id="count-above-most"),
        pytest.param(17, [], id="most-above-committee-bits"),
        pytest.param(16, [3], id="not-power-of-two"),
        pytest.param(16, [2, 2], id="repeated-count"),
        pytest.param(16, [0], id="zero-count"),
    ],
)
def test_committee_counts_invalid(most: int, counts: list[int]) -> None:
    """Committee counts that break a rule of PQ fail with code 0."""
    replacements = {"X_MAX_COMMITTEE_COUNT_PER_SLOT": most, "X_COMMITTEE_COUNTS": counts}
    with raises(SszError, COMMITTEE_RULES) as error:
        consensus.compute_fork_digest("mainnet", bytes(32), 0, replacements)
    assert error.value.code == 0
