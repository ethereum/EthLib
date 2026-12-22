"""The cases of the official test suites at every fork in scope."""

import hashlib
import json
from dataclasses import dataclass
from functools import cache
from pathlib import Path

import archives
from ethlib import JsonValue
from json_values import as_list, as_object, as_str, load

EXECUTION = "execution-specs/tests@v21.0.3/fixtures"
# The devnet pre-releases of execution-spec-tests, by the suite name of their report.
HEZE_DEVNET = "tests-heze-devnet"
HEGOTA_DEVNET = "tests-hegota-devnet"
DEVNETS = {
    HEZE_DEVNET: "execution-specs/tests-heze-devnet@v3.0.0/fixtures",
    HEGOTA_DEVNET: "execution-specs/tests-hegota-devnet@v0.1.0/fixtures",
}
# Run this release separately from the devnets above. The same test ID may change its answer.
HEGOTA_DEVNET_1 = "hegota-devnet-1"
HEGOTA_DEVNET_1_ARCHIVE = "execution-specs/tests-hegota-devnet@v1.0.0/fixtures"
CONSENSUS = {
    "mainnet": "consensus-specs/v1.7.0/mainnet",
    "minimal": "consensus-specs/v1.7.0/minimal",
}
# The fork choice compliance tests of the same release, at the minimal preset only.
COMPLIANCE = "consensus-specs/v1.7.0/comptests"

# The source of ethereum/legacytests at its pinned commit, and the directory that holds its files.
LEGACY = "legacytests@1f581b8c/source"
LEGACY_ROOT = "legacytests-1f581b8ccdc4c63acf5f2c5c1b155c690c32a8eb"

# The state tests of ethereum/tests in the form of blockchain tests.
# Each runs its one block through the state transition only.
LEGACY_STATE_DIRECTORIES = (
    "Constantinople/BlockchainTests/GeneralStateTests",
    "Cancun/BlockchainTests/GeneralStateTests",
)

# The blockchain tests of ethereum/legacytests.
# The directory Constantinople holds the networks up to Constantinople Fix.
# The directory Cancun holds the later ones.
LEGACY_DIRECTORIES = (
    "Constantinople/BlockchainTests/ValidBlocks",
    "Constantinople/BlockchainTests/InvalidBlocks",
    "Cancun/BlockchainTests/ValidBlocks",
    "Cancun/BlockchainTests/InvalidBlocks",
    "Cancun/BlockchainTests/TransitionTests",
    *LEGACY_STATE_DIRECTORIES,
)

# The forged blocks name no exception, so no check can tell why a client rejects them.
LEGACY_FORGED = "bcForgedTest"

# The networks of the legacy blockchain tests from Frontier to Cancun, with the forks of EthLib.
# A transition network switches forks at block 5, or at time 15,000 from Shanghai on.
# Each transition comes after the fork that it leaves.
LEGACY_FORKS = {
    "Frontier": ("frontier",),
    "FrontierToHomesteadAt5": ("frontier", "homestead"),
    "Homestead": ("homestead",),
    "HomesteadToDaoAt5": ("homestead", "daoFork"),
    "HomesteadToEIP150At5": ("homestead", "tangerineWhistle"),
    "EIP150": ("tangerineWhistle",),
    "EIP158": ("spuriousDragon",),
    "EIP158ToByzantiumAt5": ("spuriousDragon", "byzantium"),
    "Byzantium": ("byzantium",),
    "ByzantiumToConstantinopleFixAt5": ("byzantium", "petersburg"),
    "Constantinople": ("constantinople",),
    "ConstantinopleFix": ("petersburg",),
    "Istanbul": ("istanbul",),
    "Berlin": ("berlin",),
    "BerlinToLondonAt5": ("berlin", "london"),
    "London": ("london",),
    "Paris": ("paris",),
    "ParisToShanghaiAtTime15k": ("paris", "shapella"),
    "Shanghai": ("shapella",),
    "ShanghaiToCancunAtTime15k": ("shapella", "dencun"),
    "Cancun": ("dencun",),
}

# The forks from Paris on, whose blocks carry no proof of work and no ommers.
PROOF_OF_STAKE_FORKS = ("paris", "shapella", "dencun")

# The network Constantinople runs EIP-1283, which EIP-1716 removed before the fork reached mainnet.
# EthLib treats Constantinople as Petersburg, so the state transition leaves that network out.
# Its headers, ommers and rewards are those of Petersburg, so the other groups run it.
LEGACY_EIP1283 = "Constantinople"

# The networks of the legacy blockchain tests that are out of scope.
# The transition to Paris at a total difficulty needs a rule that EthLib leaves out (decision 39).
LEGACY_OUT_OF_SCOPE = {"ArrowGlacierToParisAtDiffC0000"}

# The formats of execution-spec-tests that the parity leaves out, each with its reason.
# Every other format is in scope: the runners run it, or their plan names what brings it.
EXCLUDED_FORMATS = {
    "blockchain_test_sync": "it checks the sync of a client, which no specification defines",
}


def in_scope(format_name: str) -> bool:
    """Whether the fixtures of a format become cases: every format that is not left out."""
    return format_name not in EXCLUDED_FORMATS


# The networks of execution-spec-tests from Frontier to Amsterdam.
# Each transition comes after the fork that it leaves.
# The BPO scenario networks after Amsterdam change only the blob schedule of the chain.
EXECUTION_FORKS = (
    "Frontier",
    "Homestead",
    "TangerineWhistle",
    "SpuriousDragon",
    "Byzantium",
    "ConstantinopleFix",
    "Istanbul",
    "Berlin",
    "London",
    "Paris",
    "ParisToShanghaiAtTime15k",
    "Shanghai",
    "ShanghaiToCancunAtTime15k",
    "Cancun",
    "CancunToPragueAtTime15k",
    "Prague",
    "PragueToOsakaAtTime15k",
    "Osaka",
    "OsakaToBPO1AtTime15k",
    "BPO1",
    "BPO1ToBPO2AtTime15k",
    "BPO2",
    "BPO2ToBPO3AtTime15k",
    "BPO3ToBPO4AtTime15k",
    "BPO2ToAmsterdamAtTime15k",
    "Amsterdam",
    "AmsterdamToBPOIncreaseAtTime15k",
    "AmsterdamBPOIncrease",
    "AmsterdamToBPODecreaseAtTime15k",
    "AmsterdamBPODecrease",
)

# The networks of the devnets from Bogota on, the execution side of Hegotá.
# The two Hegotá devnets run separately. Their Engine API formats still need a runner.
BOGOTA_NETWORKS = (
    "AmsterdamToBogotaAtTime15k",
    "Bogota",
    "BogotaToBPOIncreaseAtTime15k",
    "BogotaBPOIncrease",
    "BogotaToBPODecreaseAtTime15k",
    "BogotaBPODecrease",
)

# The forks of consensus-specs from Phase 0 to Heze.
CONSENSUS_FORKS = (
    "phase0",
    "altair",
    "bellatrix",
    "capella",
    "deneb",
    "electra",
    "fulu",
    "gloas",
    "heze",
)


@dataclass(frozen=True)
class Case:
    """One case: its suite, preset, fork, group of cases, identifier and path in the archive."""

    suite: str
    preset: str
    fork: str
    group: str
    id: str
    path: str

    @property
    def row(self) -> str:
        """The row of the report: suite, preset, fork and runner, separated by spaces."""
        return " ".join((self.suite, self.preset or "-", self.fork, self.group.split("/")[0]))

    @property
    def rank(self) -> int:
        """The place of the case's fork on the timeline."""
        execution = EXECUTION_FORKS + BOGOTA_NETWORKS
        forks = {
            "execution-spec-tests": execution,
            **dict.fromkeys(DEVNETS, execution),
            HEGOTA_DEVNET_1: execution,
            "legacytests": tuple(LEGACY_FORKS),
        }
        return forks.get(self.suite, CONSENSUS_FORKS).index(self.fork)


# The index of a release of execution-spec-tests, in its archive.
INDEX = "fixtures/.meta/index.json"


def execution_index(name: str = EXECUTION) -> list[dict[str, JsonValue]]:
    """The entries of the index of a release: one fixture each, with its format and network."""
    return _read_index(archives.unpack(name, INDEX))


def _read_index(root: Path) -> list[dict[str, JsonValue]]:
    return [as_object(entry) for entry in as_list(load(root / INDEX), "test_cases")]


def _execution_cases(
    suite: str, index: list[dict[str, JsonValue]], networks: tuple[str, ...]
) -> list[Case]:
    """The cases of the given networks in a release index, in index order."""
    return [
        Case(
            suite,
            "",
            as_str(entry, "fork"),
            as_str(entry, "format"),
            as_str(entry, "id"),
            "fixtures/" + as_str(entry, "json_path"),
        )
        for entry in index
        if in_scope(as_str(entry, "format")) and entry["fork"] in networks
    ]


def execution_cases() -> list[Case]:
    """Every fixture of the formats and networks in scope, from the index of the release."""
    return _execution_cases("execution-spec-tests", execution_index(), EXECUTION_FORKS)


def hegota_devnet_1_cases(index: list[dict[str, JsonValue]]) -> list[Case]:
    """The Bogota networks of devnet-1, including tests with an ID shared with devnet-0."""
    return _execution_cases(HEGOTA_DEVNET_1, index, BOGOTA_NETWORKS)


def devnet_cases(suite: str) -> list[Case]:
    """The cases of a devnet whose identifier the pinned release lacks.

    The list is computed once and kept in the cache, since both indexes take gigabytes to read.
    """
    # A case that the pinned release holds with another hash is a refill of the same test.
    # The Heze devnet refills about 134,000 cases, which take about 11 hours on four workers.
    name = DEVNETS[suite]
    pinned = archives.fetch_archives.load(archives.REPO)[EXECUTION]
    devnet = archives.fetch_archives.load(archives.REPO)[name]
    scope = json.dumps([sorted(EXCLUDED_FORMATS), EXECUTION_FORKS, BOGOTA_NETWORKS]).encode()
    key = hashlib.sha256(pinned.sha256.encode() + devnet.sha256.encode() + scope).hexdigest()
    archive_cache = archives.cache()
    listing = archive_cache / f"{devnet.sha256}.new-cases-{key[:16]}.json"
    # Both indexes are unpacked before the lock, since unpacking takes the same lock.
    roots = archives.unpack(EXECUTION, INDEX), archives.unpack(name, INDEX)
    # One process computes the list while the others wait, so one process reads the indexes.
    with archives.fetch_archives.locked(archive_cache, devnet):
        if not listing.is_file():
            known = {_index_key(entry) for entry in _read_index(roots[0])}
            entries: list[tuple[str, str, str, str]] = []
            for entry in _read_index(roots[1]):
                ident, group, fork = key = _index_key(entry)
                if (
                    in_scope(group)
                    and fork in EXECUTION_FORKS + BOGOTA_NETWORKS
                    and key not in known
                ):
                    entries.append((fork, group, ident, "fixtures/" + as_str(entry, "json_path")))
            listing.write_text(json.dumps(entries))
    # Each row of the listing is the network, the format, the identifier and the path of a case.
    return [
        Case(suite, "", as_str(row, 0), as_str(row, 1), as_str(row, 2), as_str(row, 3))
        for row in as_list(load(listing))
    ]


def _index_key(entry: dict[str, JsonValue]) -> tuple[str, str, str]:
    """The identifier, the format and the network of an entry of a release index."""
    return as_str(entry, "id"), as_str(entry, "format"), as_str(entry, "fork")


def consensus_cases() -> list[Case]:
    """Every case directory of both presets, at the forks from Phase 0 to Heze."""
    cases = [
        case
        for preset, name in CONSENSUS.items()
        for case in _consensus_layout("consensus-spec-tests", name, preset)
    ]
    return sorted(cases, key=lambda case: case.path)


def compliance_cases() -> list[Case]:
    """Every fork choice compliance case, at the forks from Phase 0 to Heze."""
    cases = _consensus_layout("fork-choice-compliance", COMPLIANCE, "minimal")
    return sorted(cases, key=lambda case: case.path)


def _consensus_layout(suite: str, name: str, preset: str) -> set[Case]:
    """Every case directory of one preset in an archive of consensus-specs."""
    cases = set()
    archive = archives.fetch_archives.load(archives.REPO)[name]
    for member in archives.fetch_archives.members(archive, archives.cache()):
        # tests/<preset>/<fork>/<runner>/<handler>/<suite>/<case>/<file>
        parts = member.split("/")
        if len(parts) == 8 and parts[1] == preset and parts[2] in CONSENSUS_FORKS:
            path = "/".join(parts[:7])
            cases.add(Case(suite, preset, parts[2], f"{parts[3]}/{parts[4]}", path, path))
    return cases


def legacy_networks(root: Path) -> set[str]:
    """Every network of the legacy blockchain tests under `root`."""
    return {network for _, _, network, _ in _legacy_index(root)}


def legacy_cases(root: Path) -> list[Case]:
    """Every legacy blockchain test from Frontier to Cancun under `root`, once per group."""
    return [
        Case("legacytests", "", network, group, f"{path}::{name}", path)
        for path, name, network, groups in _legacy_index(root)
        if network in LEGACY_FORKS and LEGACY_FORGED not in path.split("/")
        for group in groups
    ]


def _legacy_groups(directory: str, fixture: dict[str, JsonValue]) -> tuple[str, ...]:
    """The groups of runners of a test: the state transition, headers, ommers and the DAO Fork."""

    # An error in the header of an ommer belongs to the header checks.
    def ommers(entry: dict[str, JsonValue]) -> bool:
        named = any(
            "Uncle" in as_str(value)
            for key, value in entry.items()
            if key.startswith("expectException")
        )
        return named or ("blockHeader" in entry and bool(entry.get("uncleHeaders")))

    network = as_str(fixture, "network")
    transition = () if network == LEGACY_EIP1283 else ("legacy_blockchain",)
    if directory in LEGACY_STATE_DIRECTORIES:
        return transition
    groups = (*transition, "legacy_header")
    # From Paris a block must hold no ommers, so the ommer checks have nothing to run.
    proof_of_stake = any(fork in PROOF_OF_STAKE_FORKS for fork in LEGACY_FORKS.get(network, ()))
    if not proof_of_stake and any(ommers(as_object(entry)) for entry in as_list(fixture, "blocks")):
        groups += ("legacy_ommers",)
    if "daoFork" in LEGACY_FORKS.get(network, ()):
        groups += ("legacy_dao",)
    return groups


@cache
def _legacy_index(root: Path) -> tuple[tuple[str, str, str, tuple[str, ...]], ...]:
    """Each blockchain test under `root`: its path from `root`, its name, network and groups."""
    index: list[tuple[str, str, str, tuple[str, ...]]] = []
    for directory in LEGACY_DIRECTORIES:
        for path in sorted((root / directory).rglob("*.json")):
            for name, value in as_object(load(path)).items():
                fixture = as_object(value)
                index.append(
                    (
                        path.relative_to(root).as_posix(),
                        name,
                        as_str(fixture, "network"),
                        _legacy_groups(directory, fixture),
                    )
                )
    return tuple(index)
