"""The presets, configurations and parameters of EthLib against the files of consensus-specs."""

import hashlib
from pathlib import Path

import pytest
from ruamel.yaml import YAML

from ethlib import JsonValue, consensus
from ethlib.errors import SszError
from json_values import as_object, typed
from raising import raises

# The files are the mainnet and minimal presets from Phase 0 to Gloas, and the two configurations.
# They are byte-for-byte copies from ethereum/consensus-specs, at the pin of `tests/sources.toml`.
# They sit in `tests/consensus/parameters/`, whose `SHA256SUMS` fixes their digests.

FILES = Path(__file__).resolve().parents[4] / "tests" / "consensus" / "parameters"

PRESETS = ("mainnet", "minimal")

# The forks of the beacon chain up to Gloas, in order, as consensus-specs names them.
FORKS = ("phase0", "altair", "bellatrix", "capella", "deneb", "electra", "fulu", "gloas")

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
# Heze and Izar, the forks after Gloas in the release, are not forks of EthLib.
# So their values are left out.
# The rest belong to the feature forks of EIP-8198 and EIP-7805, which no fork includes.
NOT_IN_CONFIG = {
    "MESSAGE_DOMAIN_INVALID_SNAPPY",
    "MESSAGE_DOMAIN_VALID_SNAPPY",
    "HEZE_FORK_VERSION",
    "HEZE_FORK_EPOCH",
    "IZAR_FORK_VERSION",
    "IZAR_FORK_EPOCH",
    "UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY",
    "EIP8198_FORK_VERSION",
    "EIP8198_FORK_EPOCH",
    "SLOT_DURATION_MS_EIP8198",
    "MIN_BLOB_DATA_RETENTION_MS",
    "EIP7805_FORK_VERSION",
    "EIP7805_FORK_EPOCH",
    "INCLUSION_LIST_DUE_BPS",
    "MAX_REQUEST_INCLUSION_LIST",
    "MIN_SLOTS_FOR_INCLUSION_LISTS_REQUESTS",
    "MAX_TRANSACTIONS_BYTES_PER_INCLUSION_LIST",
}

# Configuration values that EthLib holds and the pinned files lack, with their values.
# consensus-specs PR #6072 adds the epoch of EIP-8560 to both files after the release.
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
    assert consensus.preset(name) == _canonical(expected)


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
    assert NOT_IN_CONFIG <= set(source)
    expected = {key: value for key, value in source.items() if key not in NOT_IN_CONFIG}
    assert not set(AFTER_RELEASE) & set(source)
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
NOT_IN_NETWORK = {
    "sepolia": {"MIN_TRANSACTION_GAS", "CONFIRMATION_BYZANTINE_THRESHOLD"},
    "hoodi": {"CONFIRMATION_BYZANTINE_THRESHOLD"},
}

# The values that a network file lacks, which Lean takes from the table of EIP-8560.
# EIP-8560, section Activation and End, sets the epoch of each network,
# as Consensus/Config.lean cites it.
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
