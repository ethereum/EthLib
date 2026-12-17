"""The runner of each group of cases that EthLib can run, and the plan for every other group."""

import re
from collections import Counter
from collections.abc import Callable, Mapping, Sequence
from functools import cache, lru_cache
from pathlib import Path
from typing import TypedDict

import pytest

from consensus.containers import (
    CONTAINERS,
    FORKS as CONSENSUS_FORK,
    case_forks,
)
from consensus.test_epoch_processing import HANDLERS as EPOCH_STEPS, runs as runs_epoch_step
from consensus.test_fork import runs as runs_upgrade
from consensus.test_fork_choice import (
    COMPLIANCE as FORK_CHOICE_COMPLIANCE,
    FAST_CONFIRMATION,
    GLOAS_HANDLERS as GLOAS_FORK_CHOICE,
    HANDLERS as FORK_CHOICE,
    runs as runs_fork_choice,
)
from consensus.test_genesis import HANDLERS as GENESIS, runs as runs_genesis
from consensus.test_gossip_validation import TOPICS as GOSSIP_TOPICS, runs as runs_gossip
from consensus.test_light_client_data_collection import runs_data_collection
from consensus.test_light_client_proofs import SPECIFIED as LIGHT_CLIENT_PROOF_FORKS
from consensus.test_light_client_sync import SPECIFIED as LIGHT_CLIENT_FORKS, runs_sync
from consensus.test_operations import HANDLERS as OPERATIONS, runs as runs_operation
from consensus.test_rewards import HANDLERS as REWARDS, runs as runs_rewards
from consensus.test_ssz_static import check_past_limit, is_past_limit
from consensus.test_transition import GROUPS as TRANSITION_GROUPS, runs as runs_transition
from engine.cases import EXCEPTIONS as ENGINE_EXCEPTIONS
from ethlib import JsonValue
from ethlib.serialization.rlp import Item
from json_values import (
    as_int as as_json_int,
    as_list as as_json_list,
    as_object,
    as_optional_str,
    as_str,
    load,
)
from raising import raises_shape
from rlp_items import as_int, as_list
from transactions.expected_errors import FRAME_TX_TYPE, expected_template, kind_of
from transactions.test_inclusion_archive import names_in_block
from transactions.test_transactions import CHAIN_ID, FORK_OF_NETWORK
from yaml_values import load as load_yaml

from . import legacy, reorg
from .catalogue import BOGOTA_NETWORKS, HEGOTA_DEVNET, HEZE_DEVNET, Case

# The groups that no runner covers yet, with the pull requests of the plan that bring them.
# A key is a runner, or a runner and a handler, of consensus-spec-tests.
# A key may also be a format of execution-spec-tests.
NOT_YET = {
    "epoch_processing": "beacon state transition (consensus track C13 to C40)",
    "finality": "a fork or handler that the runner of finality does not cover yet",
    "fork": "beacon state transition (consensus track C13 to C40)",
    "genesis": "the genesis after Phase 0 (consensus track C26 to C40)",
    "operations": "beacon state transition (consensus track C13 to C40)",
    "random": "a fork or handler that the runner of random does not cover yet",
    "sanity": "a fork or handler that the runner of sanity does not cover yet",
    "transition": "a fork or handler that the runner of transition does not cover yet",
    # The bare list types of the suite of limits, which EthLib names only as fields of a container.
    # Each is a field of a container whose cases of that suite run, so they check the same limit.
    # At Heze the block body holds no deposits, so EthLib has no list of deposits there.
    **{
        f"ssz_static/{name}": "a bare list type, whose limit the cases of its container check"
        for name in (
            "AggregationBits",
            "Attestations",
            "AttesterSlashings",
            "AttestingIndices",
            "BLSToExecutionChanges",
            "BlobKZGCommitments",
            "BuilderDepositRequests",
            "BuilderExitRequests",
            "BuilderPQRegistrationRequests",
            "CellsBitList",
            "ConsolidationRequests",
            "DataColumn",
            "Deposits",
            "KZGProofs",
            "PayloadAttestations",
            "ProposerSlashings",
            "Transactions",
            "ValidatorPQRegistrationRequests",
            "VoluntaryExits",
            "WithdrawalRequests",
            "Withdrawals",
        )
    },
}

# The plan at Gloas and Heze, by the steps of the track for Glamsterdam and Hegotá.
# A key is a runner, a runner and a handler, or a format, as in NOT_YET.
# At these forks an entry here comes before the entry of NOT_YET.
_GLOAS: dict[str, str] = {}
_HEZE: dict[str, str] = {}
# The fork of EthLib that the Bogota of a devnet runs at, by suite.
# The Bogota of hegota-devnet-0 holds EIP-8141, 7851, 8151 and the execution side of 8483.
# That is the scope of EthLib's Hegotá.
_BOGOTA_FORK = {HEGOTA_DEVNET: "hegota"}
# The plan for the Bogota networks of every other suite, by suite.
_OTHER_BOGOTA = {HEZE_DEVNET: "the Bogota of the Heze devnet: EIP-7805 (G89) and EIP-8198 (G94)"}
# The plan for the formats of hegota-devnet-0 that no runner covers at Hegotá yet.
_BOGOTA: dict[str, str] = dict.fromkeys(
    ("blockchain_test_engine", "blockchain_test_engine_x", "blockchain_test_engine_reorg"),
    "the Engine API of Hegotá, which names no version of engine_newPayload yet",
)
# The reorg tests whose fixtures send transactions to a pool, by module and function.
# The runner refuses an unlisted script that sends a transaction.
_REORG_POOL_TESTS = frozenset(
    {
        "tests/reorg/test_payload_building_reorg.py::test_pool_tx_built_after_reorg_out",
        "tests/reorg/test_payload_building_reorg.py::test_pool_tx_reorged_out_of_built_payload",
        "tests/reorg/test_payload_building_reorg.py::test_two_built_payloads_same_parent",
        "tests/reorg/test_tx_receipts_logs_reorg.py::test_txpool_reinjection_after_reorg",
    }
)
NOT_YET_AT = {
    "gloas": _GLOAS,
    "heze": _HEZE,
}

# The fixtures use the deposit contract of mainnet, at the address of EIP-6110.
# It is given as the checksummed text of a genesis file, so the deposits read that form too.
DEPOSIT_CONTRACT_ADDRESS = "0x00000000219ab540356cBB839Cbe05303d7705Fa"


# A state test file can hold many megabytes, so only the last files read stay in memory.
@lru_cache(maxsize=16)
def _fixtures(path: Path) -> dict[str, JsonValue]:
    return as_object(load(path))


def _fixture(root: Path, case: Case) -> dict[str, JsonValue]:
    """The fixture of a case, in the file that the case names."""
    return as_object(_fixtures(root / case.path), case.id)


def _transaction(root: Path, case: Case) -> None:
    from ethlib.execution import transactions

    fixture = _fixture(root, case)
    tx = _hex(as_str(fixture, "txbytes"))
    outcome = as_object(fixture, "result", case.fork)
    fork = network_forks(case.suite)[case.fork]
    if "exception" in outcome and kind_of(tx) == FRAME_TX_TYPE:
        # The static rules of EIP-8141 have no field layout to derive one message from.
        # So the error names one of the exceptions, as the checks against the block do.
        with pytest.raises(ValueError) as error:
            transactions.check(fork, CHAIN_ID, tx)
        expected = as_str(outcome, "exception").split("|")
        assert any(names_in_block(e, str(error.value)) for e in expected), (
            expected,
            str(error.value),
        )
    elif "exception" in outcome:
        intrinsic = int(as_str(outcome.get("intrinsicGas", "0x0")), 16) or None
        template = expected_template(as_str(outcome, "exception"), fork, tx, CHAIN_ID, intrinsic)
        with raises_shape(ValueError, template):
            transactions.check(fork, CHAIN_ID, tx)
    else:
        checked = transactions.check(fork, CHAIN_ID, tx)
        assert checked.sender == _hex(as_str(outcome, "sender"))
        assert checked.intrinsic_gas == int(as_str(outcome, "intrinsicGas"), 16)
        assert transactions.tx_hash(fork, tx) == _hex(as_str(outcome, "hash"))


def _scalar(value: str) -> bytes:
    number = int(value, 16)
    return number.to_bytes((number.bit_length() + 7) // 8, "big")


def _hex(value: str) -> bytes:
    return bytes.fromhex(value.removeprefix("0x"))


def pre_state(pre: dict[str, JsonValue]) -> bytes:
    """The state in the form of the state root export: address, nonce, balance, code, storage."""
    from ethlib.serialization import rlp

    return rlp.encode(
        [
            [
                _hex(address),
                _scalar(as_str(a, "nonce")),
                _scalar(as_str(a, "balance")),
                _hex(as_str(a, "code")),
                [
                    [int(k, 16).to_bytes(32, "big"), _scalar(as_str(v))]
                    for k, v in as_object(a, "storage").items()
                ],
            ]
            for address, a in pre.items()
        ]
    )


@lru_cache(maxsize=128)
def _block_hashes(number: int) -> tuple[bytes, ...]:
    """The hashes of the 256 blocks before a state test, oldest first."""
    # A state test has no chain, so block `n` has the hash `keccak256(str(n))` by convention.
    # The test `test_blockhash_zero_in_window_control` of execution-spec-tests states it.
    from ethlib.cryptography.keccak import keccak256

    return tuple(keccak256(str(n).encode()) for n in range(max(0, number - 256), number))


def _environment(env: dict[str, JsonValue]) -> bytes:
    """The ten fields of the block that a run reads, with 0 for a field the fork lacks."""
    from ethlib.serialization import rlp

    random = int(as_str(env.get("currentRandom", "0x0")), 16).to_bytes(32, "big")
    return rlp.encode(
        [
            _hex(as_str(env, "currentCoinbase")),
            _scalar(as_str(env, "currentGasLimit")),
            _scalar(as_str(env, "currentNumber")),
            _scalar(as_str(env, "currentTimestamp")),
            _scalar(as_str(env, "currentDifficulty")),
            _scalar(as_str(env.get("currentBaseFee", "0x0"))),
            random,
            _scalar(as_str(env.get("currentExcessBlobGas", "0x0"))),
            list(_block_hashes(int(as_str(env, "currentNumber"), 16))),
            _scalar(as_str(env.get("slotNumber", "0x0"))),
        ]
    )


class Account(TypedDict):
    """An account in the form of the post state of a fixture, its storage without zero slots."""

    nonce: int
    balance: int
    code: str
    storage: dict[int, int]


def _accounts(
    accounts: list[tuple[bytes, int, int, bytes, list[tuple[bytes, int]]]],
) -> dict[str, Account]:
    """The accounts of a run, by address, in the form of the post state of a fixture."""
    return {
        "0x" + address.hex(): {
            "nonce": nonce,
            "balance": balance,
            "code": "0x" + code.hex(),
            "storage": {int.from_bytes(k, "big"): v for k, v in storage},
        }
        for address, nonce, balance, code, storage in accounts
    }


def _expected_accounts(state: dict[str, JsonValue]) -> dict[str, Account]:
    return {
        address: {
            "nonce": int(as_str(a, "nonce"), 16),
            "balance": int(as_str(a, "balance"), 16),
            "code": as_str(a, "code"),
            "storage": {
                int(k, 16): int(as_str(v), 16)
                for k, v in as_object(a, "storage").items()
                if int(as_str(v), 16)
            },
        }
        for address, a in state.items()
    }


def _state_diff(
    got: dict[str, Account], expected: dict[str, Account]
) -> list[tuple[str, Account | None, Account | None]]:
    """The accounts where a run and a fixture differ, for the message of a failure."""
    return [
        (address, got.get(address), expected.get(address))
        for address in sorted(set(got) | set(expected))
        if got.get(address) != expected.get(address)
    ]


def state_test_input(
    root: Path, case: Case
) -> tuple[tuple[str, int, bytes, bytes, bytes], dict[str, JsonValue]]:
    """Read the transaction arguments and expected result of a state test."""
    fixture = _fixture(root, case)
    (post,) = as_json_list(fixture, "post", case.fork)
    post = as_object(post)
    args = (
        network_forks(case.suite)[case.fork],
        int(as_str(fixture, "config", "chainid"), 16),
        _hex(as_str(post, "txbytes")),
        pre_state(as_object(fixture, "pre")),
        _environment(as_object(fixture, "env")),
    )
    return args, post


def check_state_test_receipt(
    post: dict[str, JsonValue], logs_hash: bytes, gas_used: int, succeeded: bool | None
) -> None:
    """Check the logs and any gas and success fields pinned by a state test."""
    assert logs_hash == _hex(as_str(post, "logs")), "logs hash differs"
    receipt = as_object(post.get("receipt", {}))
    if "cumulativeGasUsed" in receipt:
        assert gas_used == int(as_str(receipt, "cumulativeGasUsed"), 16), "gas used differs"
    # A receipt before Byzantium holds a state root instead of a status.
    if "status" in receipt:
        assert succeeded == receipt["status"], "transaction status differs"


def _state_test(root: Path, case: Case) -> None:
    from ethlib.execution import transactions

    args, post = state_test_input(root, case)
    if "expectException" in post:
        with pytest.raises(ValueError) as error:
            transactions.run(*args)
        expected = as_str(post, "expectException").split("|")
        assert any(names_in_block(e, str(error.value)) for e in expected), (
            expected,
            str(error.value),
        )
        return
    run = transactions.run(*args)
    if run.state_root != _hex(as_str(post, "hash")):
        got, expected = _accounts(run.accounts), _expected_accounts(as_object(post, "state"))
        raise AssertionError(_state_diff(got, expected))
    check_state_test_receipt(post, run.logs_hash, run.gas_used, run.succeeded)
    if pinned := as_str(as_object(post.get("receipt", {})).get("rlp", "")):
        assert run.receipt == _hex(pinned), "receipt bytes differ"


# The forks of a network of the blockchain tests, in order, and how each activates.
_BLOCK_FORKS = [
    "frontier",
    "homestead",
    "tangerineWhistle",
    "spuriousDragon",
    "byzantium",
    "constantinople",
    "petersburg",
    "istanbul",
    "berlin",
    "london",
    "paris",
]
_TIME_FORKS = [
    "shapella",
    "dencun",
    "pectra",
    "fusaka",
    "bpo1",
    "bpo2",
    "bpo3",
    "bpo4",
    "bpo5",
    "glamsterdam",
    "hegota",
    "provisional",
]
# The fork of EthLib that each network runs at, in every suite.
# Each devnet gives Bogota its own EIPs, so `network_forks` adds its fork for a suite.
# The engine runners read this table without Bogota, since its Engine API formats stay planned.
_NETWORK_FORK = {
    **FORK_OF_NETWORK,
    "BPO1": "bpo1",
    "BPO2": "bpo2",
    "BPO3": "bpo3",
    "BPO4": "bpo4",
}


# The table of each suite that places Bogota.
_SUITE_NETWORK_FORK = {
    suite: {**_NETWORK_FORK, "Bogota": fork} for suite, fork in _BOGOTA_FORK.items()
}


def network_forks(suite: str) -> Mapping[str, str]:
    """The fork of EthLib that each network of a suite runs at."""
    return _SUITE_NETWORK_FORK.get(suite, _NETWORK_FORK)


# The block exceptions of the blockchain tests, by the error of the state transition.
_BLOCK_EXCEPTIONS = {
    "INCORRECT_EXCESS_BLOB_GAS": r"wrongExcessBlobGas",
    "INCORRECT_BLOB_GAS_USED": r"wrongBlobGasUsed",
    "INVALID_REQUESTS": r"wrongRequestsHash",
    "INVALID_DEPOSIT_EVENT_LAYOUT": r"deposit",
    "INVALID_GASLIMIT": r"invalidGasLimit",
    "INVALID_BASEFEE_PER_GAS": r"wrongBaseFee",
    "INVALID_WITHDRAWALS_ROOT": r"wrongWithdrawalsRoot",
    "SYSTEM_CONTRACT_EMPTY": r"systemContractEmpty",
    "SYSTEM_CONTRACT_CALL_FAILED": r"system call to .* failed",
    "RLP_STRUCTURES_ENCODING": r"does not decode|block invalid: encoding",
    "RLP_BLOCK_LIMIT_EXCEEDED": r"blockTooLarge",
    # From Amsterdam, a block carries only the hash of its access list.
    # So a list that breaks a rule of its form shows as a wrong hash.
    "INCORRECT_BLOCK_FORMAT": r"block invalid: encoding|wrongBlockAccessListHash",
    "INVALID_GAS_USED": r"wrongGasUsed",
    "INVALID_BLOCK_ACCESS_LIST": r"wrongBlockAccessListHash|blockAccessList",
    "BLOCK_ACCESS_LIST_GAS_LIMIT_EXCEEDED": r"blockAccessList .*tooManyItems",
    # A header without the field of the hash, or with one too many, does not decode.
    "INVALID_BAL_HASH": r"wrongBlockAccessListHash|block invalid: encoding",
    "INVALID_BLOCK_HASH": r"block invalid: encoding",
}


def names_block_error(exception: str, message: str) -> bool:
    """Whether an error message of the state transition names a fixture exception."""
    kind, _, name = exception.partition(".")
    if kind == "BlockException":
        return name in _BLOCK_EXCEPTIONS and re.search(_BLOCK_EXCEPTIONS[name], message) is not None
    return names_in_block(exception, message)


# The networks from Amsterdam on that only set a blob schedule of their own.
# Each maps to the network whose forks it keeps, the name of its schedule and its time.
_SCENARIOS = {
    "AmsterdamBPOIncrease": ("Amsterdam", "AmsterdamBPOIncrease", 0),
    "AmsterdamBPODecrease": ("Amsterdam", "AmsterdamBPODecrease", 0),
    "AmsterdamToBPOIncreaseAtTime15k": ("Amsterdam", "AmsterdamBPOIncrease", 15_000),
    "AmsterdamToBPODecreaseAtTime15k": ("Amsterdam", "AmsterdamBPODecrease", 15_000),
    "BogotaBPOIncrease": ("Bogota", "BogotaBPOIncrease", 0),
    "BogotaBPODecrease": ("Bogota", "BogotaBPODecrease", 0),
    "BogotaToBPOIncreaseAtTime15k": ("Bogota", "BogotaBPOIncrease", 15_000),
    "BogotaToBPODecreaseAtTime15k": ("Bogota", "BogotaBPODecrease", 15_000),
}


def _base_network(network: str) -> str:
    """The network whose forks a network keeps: itself, or the base of its blob schedule."""
    scenario = _SCENARIOS.get(network)
    return network if scenario is None else scenario[0]


def static_fork(network: str, fork_of: Mapping[str, str]) -> str | None:
    """The active fork of a network that keeps one execution fork for all its blocks."""
    return fork_of.get(_base_network(network))


def _blob_schedule(kind: str, number: int, schedule: JsonValue) -> tuple[str, int, int, int, int]:
    """A blob schedule of a chain configuration, from its activation and its fixture entry."""
    return (
        kind,
        number,
        int(as_str(schedule, "target"), 16),
        int(as_str(schedule, "max"), 16),
        int(as_str(schedule, "baseFeeUpdateFraction"), 16),
    )


def chain_of(
    fixture: dict[str, JsonValue], *, fork_of: Mapping[str, str] = _NETWORK_FORK
) -> tuple[dict[str, object], list[tuple[str, str, int]]]:
    """The chain configuration of a blockchain test, and its activations as tuples."""
    scenario = _SCENARIOS.get(as_str(fixture, "network"))
    network = _base_network(as_str(fixture, "network"))
    before, _, after = network.removesuffix("AtTime15k").partition("To")
    first = fork_of[before]
    forks = _BLOCK_FORKS + _TIME_FORKS
    activations = [
        (fork, "block" if fork in _BLOCK_FORKS else "time", 0)
        for fork in forks[: forks.index(first) + 1]
    ]
    if after:
        activations.append((fork_of[after], "time", 15_000))
    # The fixture names each blob schedule by its network, which gives its activation.
    chain = as_object(fixture, "config")
    schedules = []
    for network, schedule in as_object(chain.get("blobSchedule", {})).items():
        for fork, kind, number in activations:
            if fork == fork_of.get(network, network.lower()):
                schedules.append(_blob_schedule(kind, number, schedule))
    if scenario is not None:
        _, name, time = scenario
        schedules.append(_blob_schedule("time", time, as_object(chain, "blobSchedule", name)))
    config: dict[str, object] = {
        "chainId": int(as_str(chain, "chainid"), 16),
        "depositContractAddress": DEPOSIT_CONTRACT_ADDRESS,
        "activations": [list(a) for a in activations],
        "blobSchedules": [list(s) for s in sorted(schedules, key=lambda s: s[1])],
        # The accounts whose nonce the first block of Bogota sets to one, by EIP-8253.
        "zeroNonceStorageAccounts": [
            as_str(address) for address in as_json_list(chain.get("zeroNonceStorageAccounts", []))
        ],
    }
    return config, activations


def active_fork(activations: Sequence[tuple[str, str, int]], header: list[Item]) -> str:
    """The fork of a header: the last one whose activation its number or its time reached."""
    number = as_int(header[8])
    timestamp = as_int(header[11])
    reached = [
        fork for fork, kind, n in activations if (number if kind == "block" else timestamp) >= n
    ]
    return reached[-1]


def genesis_of(fork: str, header: dict[str, JsonValue], pre: dict[str, JsonValue]) -> bytes:
    """The genesis block of a chain, from its header in the JSON of a fixture and its state."""
    from ethlib.execution import blocks

    def number(name: str, default: int = 0) -> int:
        return int(as_str(header, name), 16) if name in header else default

    return blocks.genesis_block(
        fork,
        pre_state(pre),
        coinbase=_hex(as_str(header, "coinbase")),
        difficulty=number("difficulty"),
        gas_limit=number("gasLimit"),
        timestamp=number("timestamp"),
        extra_data=_hex(as_str(header, "extraData")),
        mix_hash=_hex(as_str(header, "mixHash")),
        nonce=_hex(as_str(header, "nonce")),
        base_fee=number("baseFeePerGas", blocks.INITIAL_BASE_FEE),
        excess_blob_gas=number("excessBlobGas"),
        slot_number=number("slotNumber"),
    )


def check_blockchain_test(
    root: Path, case: Case, transition: legacy.BlockTransition = legacy.advance_block
) -> None:
    """Check a chain fixture with a callback for blocks that the fixture expects to pass."""
    from ethlib.cryptography.keccak import keccak256
    from ethlib.serialization import rlp

    fixture = _fixture(root, case)
    config, activations = chain_of(fixture, fork_of=network_forks(case.suite))
    seal = fixture.get("sealEngine", "NoProof") != "NoProof"
    genesis = as_list(rlp.decode(_hex(as_str(fixture, "genesisRLP"))), 0)
    recent: legacy.RecentBlocks = [(active_fork(activations, genesis), rlp.encode(genesis), [])]
    pre = as_object(fixture, "pre")
    genesis_header = as_object(fixture, "genesisBlockHeader")
    # The genesis block follows from the fields of its header that the chain chooses, and the state.
    assert genesis_of(recent[0][0], genesis_header, pre) == _hex(as_str(fixture, "genesisRLP"))
    state = pre_state(pre)
    for value in as_json_list(fixture, "blocks"):
        block = as_object(value)
        raw = _hex(as_str(block, "rlp"))
        expected = as_optional_str(block.get("expectException"))
        try:
            item = as_list(rlp.decode(raw))
            fork = active_fork(activations, as_list(item[0]))
        except (IndexError, TypeError, ValueError):
            # A block whose header cannot be read is invalid.
            # A part of the wrong shape cannot be read either: the helpers raise TypeError for it.
            assert expected is not None, block
            # The block has no readable number or timestamp, so it runs at the fork of the head.
            # That fork sets how many parts the decoder expects, and so the error it reports.
            fork = recent[-1][0]
        else:
            if expected is None:
                state = transition(config, state, recent, fork, raw, seal, legacy.receipts(block))
                recent = (
                    recent
                    + [(fork, rlp.encode(item[0]), [rlp.encode(o) for o in as_list(item[2])])]
                )[-256:]
                continue
        with pytest.raises(ValueError) as error:
            legacy.advance_block(config, state, recent, fork, raw, seal)
        names = expected.split("|")
        assert any(names_block_error(e, str(error.value)) for e in names), (
            names,
            str(error.value),
        )
    assert "0x" + keccak256(recent[-1][1]).hex() == fixture["lastblockhash"]


# The fields of a header in the order of its RLP form; a header holds those of its fork.
HEADER_FIELDS = [
    "parentHash",
    "uncleHash",
    "coinbase",
    "stateRoot",
    "transactionsTrie",
    "receiptTrie",
    "bloom",
    "difficulty",
    "number",
    "gasLimit",
    "gasUsed",
    "timestamp",
    "extraData",
    "mixHash",
    "nonce",
    "baseFeePerGas",
    "withdrawalsRoot",
    "blobGasUsed",
    "excessBlobGas",
    "parentBeaconBlockRoot",
    "requestsHash",
    "blockAccessListHash",
    "slotNumber",
]

# The fields that are numbers, which RLP writes without leading zeros.
NUMBERS = {
    "difficulty",
    "number",
    "gasLimit",
    "gasUsed",
    "timestamp",
    "baseFeePerGas",
    "blobGasUsed",
    "excessBlobGas",
    "slotNumber",
}


def _header_of_json(fields: dict[str, JsonValue]) -> bytes:
    """The RLP form of a header given as the JSON of a fixture."""
    from ethlib.serialization import rlp

    items: list[bytes] = []
    for name in HEADER_FIELDS:
        if name in fields:
            raw = _hex(as_str(fields, name))
            items.append(raw.lstrip(b"\0") if name in NUMBERS else raw)
    return rlp.encode(items)


def _engine_payload(
    fixture: dict[str, JsonValue],
    payload: dict[str, JsonValue],
    state: bytes,
    recent: legacy.RecentBlocks,
) -> tuple[str, bytes, legacy.RecentBlocks]:
    """Run one payload on the chain; return its kind, and the next state and recent blocks."""
    from ethlib import engine
    from ethlib.cryptography.keccak import keccak256
    from ethlib.serialization import rlp

    config, _ = chain_of(fixture)
    method = f"engine_newPayloadV{payload['newPayloadVersion']}"
    params = as_json_list(payload, "params")
    # The chains start at Paris, so no parent is a block of proof of work to check as terminal.
    if "errorCode" in payload:
        with pytest.raises(engine.EngineError) as error:
            engine.new_payload_on_chain(
                config,
                state,
                recent,
                method,
                params,
                terminal_total_difficulty=0,
                total_difficulty=0,
            )
        assert -error.value.code == int(as_str(payload, "errorCode"))
        return "error", state, recent
    status, header, accounts = engine.new_payload_on_chain(
        config,
        state,
        recent,
        method,
        params,
        terminal_total_difficulty=0,
        total_difficulty=0,
    )
    expected = as_optional_str(payload.get("validationError"))
    if expected is None:
        assert status["status"] == "VALID", status
        assert status["latestValidHash"] == as_str(params, 0, "blockHash")
        # A valid payload gives its header and the accounts after it.
        assert header is not None and accounts is not None, status
        fork = active_fork(chain_of(fixture)[1], as_list(rlp.decode(header)))
        extended: legacy.RecentBlocks = [*recent, (fork, header, [])]
        return "valid", accounts, extended[-256:]
    names = expected.split("|")
    code, _, message = status["validationError"].partition(": ")
    if int(code) == 405:
        assert status["status"] == "INVALID", status
        assert any(names_block_error(e, message) for e in names), (status, names)
        # A payload invalid in execution names its most recent valid ancestor.
        # That is the head of the chain, which is its parent.
        # The zero hash for an ancestor before Paris never applies: engine chains start at Paris.
        assert status["latestValidHash"] == "0x" + keccak256(recent[-1][1]).hex(), status
        return "execution", state, recent
    assert ENGINE_EXCEPTIONS[int(code)] & set(names), (status, names)
    # A payload that a check before execution rejects has a null latest valid hash.
    assert status["latestValidHash"] is None, status
    return "invalid", state, recent


def _start(
    pre: dict[str, JsonValue], genesis: dict[str, JsonValue], fork: str
) -> tuple[bytes, bytes]:
    """The state of a chain before its first payload, and the header of its genesis block."""
    from ethlib.serialization import rlp

    return pre_state(pre), rlp.encode(as_list(rlp.decode(genesis_of(fork, genesis, pre)))[0])


# The fixtures of a group of blockchain_test_engine_x share one state, of up to 14 MB of JSON.
# Their state and genesis block take most of the time of a case, so a process computes them once.
@cache
def _shared_start(path: Path, fork: str) -> tuple[bytes, bytes]:
    shared = _fixtures(path)
    return _start(as_object(shared, "pre"), as_object(shared, "genesis"), fork)


def _engine_genesis(
    fixture: dict[str, JsonValue],
    pre: dict[str, JsonValue],
    genesis: dict[str, JsonValue],
    start: Callable[[str], tuple[bytes, bytes]] | None = None,
) -> tuple[str, bytes, bytes]:
    """The fork, the state and the header of the genesis block of an engine fixture, checked."""
    from ethlib.cryptography.keccak import keccak256
    from ethlib.serialization import rlp

    header = _header_of_json(genesis)
    assert "0x" + keccak256(header).hex() == genesis["hash"]
    fork = active_fork(chain_of(fixture)[1], as_list(rlp.decode(header)))
    state, computed = start(fork) if start else _start(pre, genesis, fork)
    assert computed == header
    return fork, state, header


def run_engine_chain(
    fixture: dict[str, JsonValue],
    pre: dict[str, JsonValue],
    genesis: dict[str, JsonValue],
    start: Callable[[str], tuple[bytes, bytes]] | None = None,
) -> Counter[str]:
    """Run every payload of an engine fixture on its chain; return the kind of each outcome.

    The function `start` gives the state and the genesis header at a fork, when they are known.
    """
    from ethlib.cryptography.keccak import keccak256

    fork, state, header = _engine_genesis(fixture, pre, genesis, start)
    recent: legacy.RecentBlocks = [(fork, header, [])]
    kinds: Counter[str] = Counter()
    for payload in as_json_list(fixture, "engineNewPayloads"):
        kind, state, recent = _engine_payload(fixture, as_object(payload), state, recent)
        kinds[kind] += 1
    assert "0x" + keccak256(recent[-1][1]).hex() == fixture["lastblockhash"]
    return kinds


def _blockchain_test_engine(root: Path, case: Case) -> None:
    fixture = _fixture(root, case)
    run_engine_chain(fixture, as_object(fixture, "pre"), as_object(fixture, "genesisBlockHeader"))


def _pre_alloc(case: Case) -> str:
    """The directory of the states and geneses that the fixtures of an engine_x format share."""
    return "/".join([*case.path.split("/")[:2], "pre_alloc"])


def reads(case: Case) -> list[str]:
    """The archive paths that the runner of an execution-spec-tests case reads."""
    if case.group == "blockchain_test_engine_x":
        return [case.path, _pre_alloc(case)]
    return [case.path]


def _blockchain_test_engine_x(root: Path, case: Case) -> None:
    # The fixtures of one group share their state and genesis in a file named by its hash.
    fixture = _fixture(root, case)
    path = root / _pre_alloc(case) / f"{as_str(fixture, 'preHash')}.json"
    shared = _fixtures(path)
    run_engine_chain(
        fixture,
        as_object(shared, "pre"),
        as_object(shared, "genesis"),
        lambda fork: _shared_start(path, fork),
    )


def _blockchain_test_engine_reorg(root: Path, case: Case) -> None:
    fixture = _fixture(root, case)
    fork, state, header = _engine_genesis(
        fixture, as_object(fixture, "pre"), as_object(fixture, "genesisBlockHeader")
    )
    reorg.run(fixture, chain_of(fixture)[0], state, (fork, header, []))


def _shuffle(root: Path, case: Case) -> None:
    from ethlib import consensus

    vector = as_object(load_yaml(root / case.path / "mapping.yaml"))
    seed = _hex(as_str(vector, "seed"))
    assert (
        consensus.compute_shuffled_permutation(as_json_int(vector, "count"), seed, case.preset)
        == vector["mapping"]
    )


def _custody_groups(root: Path, case: Case) -> None:
    from ethlib import consensus

    meta = as_object(load_yaml(root / case.path / "meta.yaml"))
    groups = consensus.get_custody_groups(
        as_json_int(meta, "node_id"), as_json_int(meta, "custody_group_count"), case.preset
    )
    assert groups == meta["result"]


def _custody_columns(root: Path, case: Case) -> None:
    from ethlib import consensus

    meta = as_object(load_yaml(root / case.path / "meta.yaml"))
    assert (
        consensus.compute_columns_for_custody_group(as_json_int(meta, "custody_group"), case.preset)
        == meta["result"]
    )


def _gossip(root: Path, case: Case) -> None:
    from consensus.test_gossip_validation import run_case

    run_case(case.preset, case.fork, root / case.path)


def _ssz_static(root: Path, case: Case) -> None:
    from ethlib import consensus
    from ethlib.networking import snappy

    container = case.group.split("/")[1]
    if is_past_limit(root / case.path):
        check_past_limit(case.preset, case.fork, container, root / case.path)
        return
    data = snappy.decompress((root / case.path / "serialized.ssz_snappy").read_bytes())
    expected = as_str(load_yaml(root / case.path / "roots.yaml"), "root")
    got_root, encoded = consensus.ssz_static(
        case.preset, CONSENSUS_FORK[case.fork], container, data
    )
    assert "0x" + got_root.hex() == expected
    assert encoded == data


def _single_merkle_proof(root: Path, case: Case) -> None:
    from consensus.test_light_client_proofs import _check

    # tests/<preset>/<fork>/light_client/single_merkle_proof/<container>/<case>
    container = case.path.split("/")[5]
    _check(case.preset, case.fork, container, root / case.path)


def _light_client_sync(root: Path, case: Case) -> None:
    from consensus.test_light_client_sync import run_sync_case

    run_sync_case(root / case.path, case.preset, case.fork)


def _update_ranking(root: Path, case: Case) -> None:
    from consensus.test_light_client_sync import run_ranking_case

    run_ranking_case(root / case.path, case.preset, case.fork)


def _data_collection(root: Path, case: Case) -> None:
    from consensus.test_light_client_data_collection import run_data_collection_case

    run_data_collection_case(root / case.path, case.preset)


def _merkle_proof(root: Path, case: Case) -> None:
    from consensus.test_merkle_proof import run_case

    run_case(case.preset, case.fork, root / case.path)


def _operation(root: Path, case: Case) -> None:
    from consensus.test_operations import run_case

    # tests/<preset>/<fork>/operations/<handler>/<suite>/<case>
    run_case(case.preset, case.fork, case.group.split("/")[1], root / case.path)


def _epoch_step(root: Path, case: Case) -> None:
    from consensus.test_epoch_processing import run_case

    # tests/<preset>/<fork>/epoch_processing/<handler>/<suite>/<case>
    run_case(case.preset, case.fork, case.group.split("/")[1], root / case.path)


def _rewards(root: Path, case: Case) -> None:
    from consensus.test_rewards import run_case

    # tests/<preset>/<fork>/rewards/<handler>/<suite>/<case>
    run_case(case.preset, case.fork, root / case.path)


def _transition(root: Path, case: Case) -> None:
    from consensus.test_transition import run_case

    # tests/<preset>/<fork>/<runner>/<handler>/<suite>/<case>
    run_case(case.preset, case.fork, case.group, root / case.path)


def _fork_choice(root: Path, case: Case) -> None:
    from consensus.test_fork_choice import run_case

    # tests/<preset>/<fork>/<runner>/<handler>/<suite>/<case>
    compliance = case.group.startswith("fork_choice_compliance/")
    run_case(case.preset, case.fork, root / case.path, compliance)


def _genesis(root: Path, case: Case) -> None:
    from consensus.test_genesis import run_case

    # tests/<preset>/<fork>/genesis/<handler>/<suite>/<case>
    run_case(case.preset, case.fork, case.group.split("/")[1], root / case.path)


def _upgrade(root: Path, case: Case) -> None:
    from consensus.test_fork import run_case

    # tests/<preset>/<fork>/fork/fork/<suite>/<case>
    run_case(case.preset, case.fork, root / case.path)


# The runner of each format of execution-spec-tests.
FORMAT_RUNNERS = {
    "transaction_test": _transaction,
    "state_test": _state_test,
    "blockchain_test": check_blockchain_test,
    "blockchain_test_engine": _blockchain_test_engine,
    "blockchain_test_engine_x": _blockchain_test_engine_x,
    "blockchain_test_engine_reorg": _blockchain_test_engine_reorg,
}

# The runner of each group, by format or by runner and handler.
RUNNERS = {
    **FORMAT_RUNNERS,
    "shuffling/core": _shuffle,
    "networking/get_custody_groups": _custody_groups,
    "networking/compute_columns_for_custody_group": _custody_columns,
    **{f"networking/gossip_{topic}": _gossip for topic in GOSSIP_TOPICS},
    **{f"ssz_static/{container}": _ssz_static for container in CONTAINERS},
    "light_client/single_merkle_proof": _single_merkle_proof,
    "merkle_proof/single_merkle_proof": _merkle_proof,
    "light_client/sync": _light_client_sync,
    "light_client/update_ranking": _update_ranking,
    # The served data against the blocks; choosing it needs the state transition (C23).
    "light_client/data_collection": _data_collection,
    "legacy_header": legacy.run_headers,
    **{f"operations/{handler}": _operation for handler in OPERATIONS},
    **{f"epoch_processing/{handler}": _epoch_step for handler in EPOCH_STEPS},
    **{f"rewards/{handler}": _rewards for handler in REWARDS},
    "fork/fork": _upgrade,
    **{f"fork_choice/{handler}": _fork_choice for handler in FORK_CHOICE + GLOAS_FORK_CHOICE},
    # Optimistic sync runs as a fork choice case, with the verdicts of the execution layer.
    "sync/optimistic": _fork_choice,
    # The fast confirmation cases are fork choice cases whose checks also read the rule's store.
    **{f"fast_confirmation/{suite}": _fork_choice for suite in FAST_CONFIRMATION},
    # The compliance cases are fork choice cases that a generator derives from block trees.
    **{f"fork_choice_compliance/{suite}": _fork_choice for suite in FORK_CHOICE_COMPLIANCE},
    **{group: _transition for group in TRANSITION_GROUPS},
    **{f"genesis/{handler}": _genesis for handler in GENESIS},
    "legacy_ommers": legacy.run_ommers,
    "legacy_dao": legacy.run_dao,
    "legacy_blockchain": legacy.run_blockchain,
}


def _unspecified_reorg(case: Case) -> str | None:
    """The part of a node that a reorg case needs and EthLib does not specify."""
    if case.group != "blockchain_test_engine_reorg":
        return None
    if "/peer_sync_reorg/" in case.path:
        return reorg.SYNC
    if case.id.partition("[")[0] in _REORG_POOL_TESTS:
        return reorg.POOL
    return None


def runner(case: Case):
    """The runner of a case, or `None` if EthLib cannot run it yet."""
    if case.fork in BOGOTA_NETWORKS and (case.suite not in _BOGOTA_FORK or case.group in _BOGOTA):
        return None
    if _unspecified_reorg(case) is not None:
        return None
    run = RUNNERS.get(case.group)
    if run is _ssz_static and case.fork not in case_forks(case.group.split("/")[1]):
        return None
    if run is _operation and not runs_operation(case.fork, case.group.split("/")[1]):
        return None
    if run is _single_merkle_proof and case.fork not in LIGHT_CLIENT_PROOF_FORKS:
        return None
    if run is _light_client_sync and not runs_sync(case.fork, Path(case.path).name):
        return None
    if run is _data_collection and not runs_data_collection(case.fork, Path(case.path).name):
        return None
    if run is _update_ranking and case.fork not in LIGHT_CLIENT_FORKS:
        return None
    if run is _epoch_step and not runs_epoch_step(case.fork, case.group.split("/")[1]):
        return None
    if run is _rewards and not runs_rewards(case.fork):
        return None
    if run is _upgrade and not runs_upgrade(case.fork):
        return None
    if run is _fork_choice and not runs_fork_choice(case.fork, *case.group.split("/")):
        return None
    if run is _transition and not runs_transition(case.fork, case.group):
        return None
    if run is _genesis and not runs_genesis(case.fork, case.group.split("/")[1]):
        return None
    if run is _gossip and not runs_gossip(case.fork, case.group.split("/")[1]):
        return None
    return run


def plan(case: Case) -> str | None:
    """The plan for a case that no runner covers: its fork's entry first, then the general one."""
    if case.fork in BOGOTA_NETWORKS:
        if case.suite not in _BOGOTA_FORK:
            return _OTHER_BOGOTA[case.suite]
        return _BOGOTA.get(case.group)
    if (part := _unspecified_reorg(case)) is not None:
        return part
    for table in (NOT_YET_AT.get(case.fork, {}), NOT_YET):
        for key in (case.group, case.group.split("/")[0]):
            if (entry := table.get(key)) is not None:
                return entry
    return None
