"""The fork choice of EthLib against the fork choice vectors."""

import hashlib
from pathlib import Path
from typing import Any, Literal

import pytest
from ruamel.yaml import YAML

import archives
import yaml_values
from ethlib import JsonValue, consensus
from ethlib.cryptography.kzg import BYTES_PER_BLOB, blob_to_kzg_commitment
from ethlib.networking import snappy
from json_values import as_int, as_list, as_object, as_str
from raising import raises
from records import conforms

from . import rejections
from .containers import FORKS
from .test_data_column import _kzg_case, replacements

FILES = Path(__file__).resolve().parents[4] / "tests" / "consensus" / "fork_choice"

# The handlers that EthLib runs, and the forks at which it runs them.
HANDLERS = (
    "deposit_with_reorg",
    "ex_ante",
    "get_head",
    "get_proposer_head",
    "on_block",
    "on_merge_block",
    "optimistic",
    "reorg",
    "withholding",
)
# The handlers whose cases start at Gloas.
GLOAS_HANDLERS = (
    "filter_node_tree_variants",
    "get_parent_payload_status",
    "on_attestation",
    "on_execution_payload_envelope",
    "on_payload_attestation_message",
    "payload_data_availability",
    "payload_timeliness",
    "should_apply_proposer_boost",
)
SPECIFIED = ("altair", "bellatrix", "capella", "deneb", "electra", "fulu", "gloas")

# The suites of the fast confirmation cases, which EthLib runs at every fork above.
FAST_CONFIRMATION = (
    "basic",
    "current_epoch",
    "empty_slots",
    "ffg",
    "is_one_confirmed",
    "previous_epoch",
    "reconfirmation",
    "restart_gu",
    "revert_finality",
    "variables",
)

# The suites of the fork choice compliance cases, which EthLib runs at every fork above.
COMPLIANCE = (
    "attester_slashing_test",
    "block_cover_test",
    "block_tree_test",
    "block_weight_test",
    "invalid_message_test",
    "shuffling_test",
)

# The checks that read the store of the fast confirmation rule.
# A checks step with them follows a run of that rule.
# The case leaves that run implicit at the start of each slot.
FAST_CONFIRMATION_CHECKS = (
    "previous_epoch_observed_justified_checkpoint",
    "current_epoch_observed_justified_checkpoint",
    "previous_epoch_greatest_unrealized_checkpoint",
    "previous_slot_head",
    "current_slot_head",
    "confirmed_root",
    "safe_execution_block_hash",
)

# The release archives that hold the cases.
ARCHIVES = {
    "minimal": "consensus-specs/v1.7.5/minimal",
    "mainnet": "consensus-specs/v1.7.5/mainnet",
}

# The step of each file kind of a case but a block, as the export names it.
_FILE_STEPS: tuple[
    Literal[
        "attestation",
        "attester_slashing",
        "pow_block",
        "execution_payload",
        "payload_attestation_message",
    ],
    ...,
] = (
    "attestation",
    "attester_slashing",
    "pow_block",
    "execution_payload",
    "payload_attestation_message",
)

_YAML = YAML(typ="safe")


def runs(fork: str, runner: str, handler: str) -> bool:
    """Whether EthLib runs the cases of a handler at a fork."""
    if runner == "fast_confirmation":
        return fork in SPECIFIED and handler in FAST_CONFIRMATION
    if runner == "fork_choice_compliance":
        return fork in SPECIFIED and handler in COMPLIANCE
    return fork in SPECIFIED and handler in HANDLERS + GLOAS_HANDLERS


def _load(path: Path):
    """The content of a YAML file."""
    return _YAML.load(path.read_text())


def _read(case: Path, name: str) -> bytes:
    """The bytes of an SSZ file of a case, without the Snappy framing."""
    return snappy.decompress((case / f"{name}.ssz_snappy").read_bytes())


def _hex(value: str) -> bytes:
    return bytes.fromhex(value.removeprefix("0x"))


def _inputs(case: Path, step: dict[str, JsonValue]) -> list[consensus.ForkChoiceStep]:
    """The steps that the export runs for a step of a case."""
    if "checks" in step and FAST_CONFIRMATION_CHECKS[0] in as_object(step, "checks"):
        return [("fast_confirmation", None), _input(case, step)]
    return [_input(case, step)]


def _input(case: Path, step: dict[str, JsonValue]) -> consensus.ForkChoiceStep:
    """The step that the export runs for a step of a case."""
    if "tick" in step:
        return "tick", as_int(step, "tick")
    if "checks" in step:
        checks = as_object(step, "checks")
        votes = checks.get("payload_timeliness_vote")
        root = None if votes is None else _hex(as_str(votes, "block_root"))
        return "checks", (
            "get_proposer_head" in checks,
            "viable_for_head_roots_and_weights" in checks,
            root,
        )
    if "payload_status" in step:
        status = as_object(step, "payload_status")
        latest_valid_hash = status["latest_valid_hash"]
        return "payload", (
            as_str(status, "status"),
            None if latest_valid_hash is None else _hex(as_str(latest_valid_hash)),
        )
    if "columns" in step:
        return "block", (
            _read(case, as_str(step, "block")),
            [_read(case, as_str(name)) for name in as_list(step, "columns")],
        )
    if "blobs" in step:
        # The file holds the blobs one after another.
        data = _read(case, as_str(step, "blobs"))
        blobs = [data[i : i + BYTES_PER_BLOB] for i in range(0, len(data), BYTES_PER_BLOB)]
        proofs = [_hex(as_str(proof)) for proof in as_list(step.get("proofs", []))]
        return "block", (_read(case, as_str(step, "block")), blobs, proofs)
    if "block" in step:
        return "block", _read(case, as_str(step, "block"))
    for kind in _FILE_STEPS:
        if kind in step:
            return kind, _read(case, as_str(step, kind))
    raise ValueError(f"no runner for the step {step}")


def _viable_leaves(
    read: list[consensus.LeafRead], want: list[JsonValue], gloas: bool
) -> tuple[list[tuple[bytes | int, ...]], list[tuple[bytes | int, ...]]]:
    """The viable leaves that the store gives and those that a check wants, in one order."""
    # The order of the leaves depends on the walk, so the sorted lists are compared.
    # A leaf gives its payload status from Gloas on, and only its root and weight before.
    found = [
        (leaf["root"], leaf["weight"], leaf["payload_status"])
        if gloas
        else (leaf["root"], leaf["weight"])
        for leaf in read
    ]
    fields = ("weight", "payload_status") if gloas else ("weight",)
    assert all(as_object(leaf).keys() == {"root", *fields} for leaf in want), want
    wanted = [(_hex(as_str(leaf, "root")), *(as_int(leaf, f) for f in fields)) for leaf in want]
    return sorted(found), sorted(wanted)


def _check(
    index: int,
    store: consensus.StoreRead | None,
    confirmation: consensus.FastConfirmationRead | None,
    checks: dict[str, JsonValue],
    gloas: bool,
) -> None:
    """Compare the read of the store and the fast confirmation of a step with each of its checks."""
    for key, want in checks.items():
        match key:
            case (
                "previous_epoch_observed_justified_checkpoint"
                | "current_epoch_observed_justified_checkpoint"
                | "previous_epoch_greatest_unrealized_checkpoint"
            ):
                assert confirmation is not None, key
                _check_checkpoint(confirmation[key], want)
            case (
                "previous_slot_head"
                | "current_slot_head"
                | "confirmed_root"
                | "safe_execution_block_hash"
            ):
                assert confirmation is not None, key
                assert confirmation[key] == _hex(as_str(want))
            case "proposer_boost_root":
                assert store is not None, key
                actual, expected = store["proposer_boost_root"], _hex(as_str(want))
                if actual != expected:
                    raise archives.MismatchError(
                        f"step {index} {key} expected {expected.hex()} got {actual.hex()}"
                    )
            case _:
                assert store is not None, key
                _check_store(store, key, want, checks, gloas)


def _check_checkpoint(read: consensus.CheckpointRead, want: JsonValue) -> None:
    """Compare a checkpoint of a read with the checkpoint that a check wants."""
    assert read["epoch"] == as_int(want, "epoch")
    assert read["root"] == _hex(as_str(want, "root"))


def _check_store(
    store: consensus.StoreRead, key: str, want: JsonValue, checks: dict[str, JsonValue], gloas: bool
) -> None:
    """Compare a read of the store with one check of a step."""
    match key:
        case "head":
            assert store["head"]["slot"] == as_int(want, "slot")
            assert store["head"]["root"] == _hex(as_str(want, "root"))
            if "payload_status" in as_object(want):
                assert store["head"]["payload_status"] == as_int(want, "payload_status")
        case "viable_for_head_roots_and_weights":
            leaves = store[key]
            assert leaves is not None, key
            found, wanted = _viable_leaves(leaves, as_list(want), gloas)
            assert found == wanted
        case "payload_timeliness_vote" | "payload_data_availability_vote":
            # The read asks for the votes on the block of the timeliness check.
            asked = as_str(checks, "payload_timeliness_vote", "block_root")
            assert as_str(want, "block_root") == asked
            assert store[key] == as_list(want, "votes")
        case "time":
            assert store["time_ms"] // 1000 == want
        case "genesis_time":
            assert store["genesis_time_ms"] // 1000 == want
        case "justified_checkpoint" | "finalized_checkpoint":
            _check_checkpoint(store[key], want)
        case "get_proposer_head":
            assert store["proposer_head"] == _hex(as_str(want))
        case _:
            raise ValueError(f"no runner for the check {key}")


def run_case(preset: str, fork: str, case: Path, compliance: bool = False) -> None:
    """Run every step of a case on one store, and compare each outcome with the case.

    A compliance case runs as its own runner does.
    That runner starts Gloas at epoch 0 without a configuration file.
    It checks signatures only under setting 1, and it lets a carried handler fail.
    """
    steps = _load(case / "steps.yaml")
    config_file = case / "config.yaml"
    config = replacements(_load(config_file), preset) if config_file.exists() else None
    gloas = SPECIFIED.index(fork) >= SPECIFIED.index("gloas")
    if compliance and gloas:
        config = {"GLOAS_FORK_EPOCH": 0}
    meta = _load(case / "meta.yaml") if (case / "meta.yaml").exists() else {}
    setting = (meta or {}).get("bls_setting", 0)
    # Setting 2 marks placeholder signatures, which the case must not check.
    verify = setting == 1 if compliance else setting != 2
    inputs = [_inputs(case, step) for step in steps]
    outcomes = iter(
        consensus.fork_choice(
            preset,
            FORKS[fork],
            _read(case, "anchor_state"),
            _read(case, "anchor_block"),
            [one for step in inputs for one in step],
            verify,
            config,
        )
    )
    for index, step in enumerate(steps):
        # A fast confirmation and the read after it make one checks step.
        groups = [next(outcomes) for _ in inputs[index]]
        assert all(groups), (index, groups)
        reads = [group[0] for group in groups]
        if "checks" in step:
            assert all(len(group) == 1 for group in groups), (index, groups)
            found = [read for read in reads if isinstance(read, dict)]
            assert len(found) == len(reads), (index, reads)
            stores = [read for read in found if consensus.is_store_read(read)]
            confirmations = [read for read in found if not consensus.is_store_read(read)]
            assert all(conforms(read, consensus.StoreRead) for read in stores), (index, stores)
            assert all(conforms(read, consensus.FastConfirmationRead) for read in confirmations), (
                index,
                confirmations,
            )
            assert len(stores) <= 1 and len(confirmations) <= 1, (index, reads)
            _check(
                index,
                stores[0] if stores else None,
                confirmations[0] if confirmations else None,
                step["checks"],
                gloas,
            )
        else:
            assert len(reads) == 1, (index, reads)
            outcome = reads[0]
            assert (outcome is None) == step.get("valid", True), (index, step, outcome)
            # The source rejects an invalid step where the helper of its step catches the failure.
            if outcome is not None:
                assert isinstance(outcome, consensus.ForkChoiceError), (index, outcome)
                # At activation the slashing itself must cause the rejection.
                # EIP-8560, section Blocks, disables attester slashings from that epoch.
                if case.name == "on_block_attester_slashing_activation_epoch" and "block" in step:
                    assert outcome.code == 61, (index, outcome)
                if compliance:
                    caught = rejections.CAUGHT_BY_COMPLIANCE
                elif "block" in step:
                    caught = rejections.CAUGHT_BY_BLOCK_STEP
                else:
                    caught = rejections.CAUGHT
                kind = rejections.kind_of_fork_choice(outcome.code, str(outcome))
                rejections.check(kind, caught, (case, index), str(outcome))
            # The helper's valid block cases require every carried handler to succeed too.
            if outcome is None and not compliance:
                assert all(result is None for group in groups for result in group[1:]), (
                    index,
                    groups,
                )
    assert next(outcomes, None) is None


def _cases() -> list[pytest.ParameterSet]:
    """Every vendored case, as its preset, fork and directory."""
    cases = []
    for steps in sorted(FILES.rglob("steps.yaml")):
        case = steps.parent
        preset, fork = case.relative_to(FILES).parts[:2]
        cases.append(pytest.param(preset, fork, case, id=case.relative_to(FILES).as_posix()))
    return cases


def _archive_cases() -> list[pytest.ParameterSet]:
    """Every case of the archives for a handler that EthLib runs, when the cache is set."""
    if archives.CACHE is None:
        return []
    disagreements = archives.disagreements("consensus-spec-tests")
    cases = []
    for preset, name in ARCHIVES.items():
        paths = [f"tests/{preset}/{fork}/fork_choice" for fork in SPECIFIED]
        # The optimistic sync cases run from Bellatrix to Fulu.
        sync = [fork for fork in SPECIFIED if fork not in ("altair", "gloas")]
        paths += [f"tests/{preset}/{fork}/sync" for fork in sync]
        # The fast confirmation cases are minimal only.
        if preset == "minimal":
            paths += [f"tests/{preset}/{fork}/fast_confirmation" for fork in SPECIFIED]
        base = archives.unpack(name, *paths) / "tests" / preset
        found = [
            *base.glob("*/fork_choice/*/*/*/steps.yaml"),
            *base.glob("*/sync/*/*/*/steps.yaml"),
            *base.glob("*/fast_confirmation/*/*/*/steps.yaml"),
        ]
        for steps in sorted(found):
            case = steps.parent
            fork, runner, handler = case.relative_to(base).parts[:3]
            if runs(fork, runner, handler):
                path = f"{preset}/{case.relative_to(base).as_posix()}"
                marks = [pytest.mark.archive(name)]
                # A case on which EthLib knowingly disagrees must fail.
                key = f"tests/{path}"
                listed = disagreements.get((key, f"{runner}/{handler}")) or disagreements.get(
                    (key, None)
                )
                if listed is not None:
                    marks.append(archives.expected_failure(listed))
                cases.append(pytest.param(preset, fork, case, id=path, marks=marks))
    # An empty list would skip the test in silence, so a wrong path in an archive fails here.
    if not cases:
        raise LookupError("the archives hold no fork choice case")
    return cases


def test_digests():
    lines = (FILES / "SHA256SUMS").read_text().splitlines()
    entries = [line.split() for line in lines if not line.startswith("#")]
    assert len(entries) == sum(
        1 for path in FILES.rglob("*") if path.is_file() and path.name != "SHA256SUMS"
    )
    for digest, name in entries:
        assert hashlib.sha256((FILES / name).read_bytes()).hexdigest() == digest, name


@pytest.mark.parametrize("preset, fork, case", _cases())
def test_case(preset, fork, case):
    assert runs(fork, case.parts[-4], case.parts[-3])
    run_case(preset, fork, case, case.parts[-4] == "fork_choice_compliance")


@archives.parametrize("preset, fork, case", _archive_cases)
def test_archive_case(preset, fork, case):
    run_case(preset, fork, case)


# The case whose block is the first with a payload, on a terminal block of proof of work.
_MERGE = FILES / "minimal/bellatrix/fork_choice/on_merge_block/pyspec_tests/all_valid"
_TERMINAL = "pow_block_0xc20f913a5015f57e35aa110a9f30f9f90b51adf9402dba131518c4a6c61305f7"
_MERGE_BLOCK = "block_0x6ec5ad13d2bf5a7d927b2e731692ecd2a42a7942b9e21aacc8589583e23288d4"


@pytest.mark.parametrize(("difficulty", "valid"), [(1, True), (0, True), (-1, False)])
def test_merge_block_on_genesis(difficulty: int, valid: bool) -> None:
    """A terminal block whose parent hash is zero needs only the terminal total difficulty."""
    config = _load(_MERGE / "config.yaml")
    total = int(config["TERMINAL_TOTAL_DIFFICULTY"]) + difficulty
    terminal = _read(_MERGE, _TERMINAL)
    # The case's terminal block loses its parent, and its total difficulty becomes `total`.
    # Rule: the merge check of the Bellatrix fork choice, as consensus-specs PR 5952 changed it.
    genesis = terminal[:32] + bytes(32) + total.to_bytes(32, "little")
    steps: list[consensus.ForkChoiceStep] = [
        ("tick", 0),
        ("pow_block", genesis),
        ("tick", 6),
        ("block", _read(_MERGE, _MERGE_BLOCK)),
    ]
    outcomes = consensus.fork_choice(
        "minimal",
        FORKS["bellatrix"],
        _read(_MERGE, "anchor_state"),
        _read(_MERGE, "anchor_block"),
        steps,
        True,
        replacements(config, "minimal"),
    )
    block = outcomes[-1][0]
    if valid:
        assert block is None
    else:
        assert isinstance(block, consensus.ForkChoiceError)
        assert "is not terminal" in str(block)


# A leaf of the store, which gives its payload status at every fork.
_LEAF: consensus.LeafRead = {"root": bytes([1]) * 32, "weight": 32_000_000_000, "payload_status": 0}


def test_viable_leaves_before_gloas():
    # Before Gloas a check gives no payload status, so the root and the weight decide.
    want: list[JsonValue] = [{"root": "0x" + "01" * 32, "weight": 32_000_000_000}]
    found, wanted = _viable_leaves([_LEAF], want, gloas=False)
    assert found == wanted == [(_LEAF["root"], 32_000_000_000)]
    found, wanted = _viable_leaves([{**_LEAF, "weight": 0}], want, gloas=False)
    assert found != wanted


def test_viable_leaves_from_gloas():
    # From Gloas the payload status of each leaf is compared too.
    want: list[JsonValue] = [
        {"root": "0x" + "01" * 32, "weight": 32_000_000_000, "payload_status": 1}
    ]
    found, wanted = _viable_leaves([_LEAF], want, gloas=True)
    assert found != wanted
    found, wanted = _viable_leaves([{**_LEAF, "payload_status": 1}], want, gloas=True)
    assert found == wanted


_FULU = FILES / "minimal" / "fulu" / "fork_choice"
_MISSING = _FULU / "on_block" / "pyspec_tests" / "on_block_peerdas__not_available"


def test_missing_sampling_columns() -> None:
    # The pinned Fulu step gives an unavailable source with (block, []).
    # Send the block alone to make the source answer successfully with zero sidecars.
    # Under Fulu, Custody sampling, node 0 needs eight columns of this block with blobs.
    steps = yaml_values.load(_MISSING / "steps.yaml")
    name = as_str(steps, 4, "block")
    state = _read(_MISSING, "anchor_state")
    anchor = _read(_MISSING, "anchor_block")
    config = replacements(as_object(yaml_values.load(_MISSING / "config.yaml")), "minimal")
    inputs: list[consensus.ForkChoiceStep] = [
        ("tick", as_int(steps, 2, "tick")),
        ("block", _read(_MISSING, name)),
        ("checks", False),
    ]
    # Without a node, replay samples only the columns the step gives.
    assert consensus.fork_choice("minimal", "fusaka", state, anchor, inputs[:2], config=config) == [
        [None],
        [None],
    ]
    tick, rejected, reads = consensus.fork_choice_with_sampling(
        0, 4, "minimal", "fusaka", state, anchor, inputs, config=config
    )
    assert tick == [None]
    (error,) = rejected
    assert isinstance(error, consensus.ForkChoiceError)
    assert error.code == 32
    root = name.removeprefix("block_")
    assert str(error) == f"the sampled columns of the block {root} are not available"
    # A failed block leaves the head at the anchor.
    (read,) = reads
    assert isinstance(read, dict) and consensus.is_store_read(read)
    assert read["head"]["root"] == _hex(as_str(steps, 3, "checks", "head", "root"))


def test_sampling_without_blobs() -> None:
    # In this Fulu vector the first block has no blobs, so an empty answer suffices.
    case = _FULU / "get_proposer_head" / "pyspec_tests" / "basic_is_head_root"
    steps = yaml_values.load(case / "steps.yaml")
    inputs: list[consensus.ForkChoiceStep] = [
        ("tick", as_int(steps, 2, "tick")),
        ("block", _read(case, as_str(steps, 4, "block"))),
    ]
    assert consensus.fork_choice_with_sampling(
        0,
        4,
        "minimal",
        "fusaka",
        _read(case, "anchor_state"),
        _read(case, "anchor_block"),
        inputs,
        config=replacements(as_object(yaml_values.load(case / "config.yaml")), "minimal"),
    ) == [[None], [None]]


@pytest.mark.parametrize(
    ("count", "changes"),
    [
        (4, {"NUMBER_OF_CUSTODY_GROUPS": 129}),
        (0, {"SAMPLES_PER_SLOT": 0}),
    ],
)
def test_sampling_empty_selection(count: int, changes: dict[str, int]) -> None:
    # Under these test-only configurations Custody sampling selects no column.
    steps = yaml_values.load(_MISSING / "steps.yaml")
    config = replacements(as_object(yaml_values.load(_MISSING / "config.yaml")), "minimal")
    state = _read(_MISSING, "anchor_state")
    anchor = _read(_MISSING, "anchor_block")
    inputs: list[consensus.ForkChoiceStep] = [
        ("tick", as_int(steps, 2, "tick")),
        ("block", _read(_MISSING, as_str(steps, 4, "block"))),
    ]
    expected = consensus.fork_choice(
        "minimal", "fusaka", state, anchor, inputs, config=config | changes
    )
    assert expected == [[None], [None]]
    assert (
        consensus.fork_choice_with_sampling(
            0, count, "minimal", "fusaka", state, anchor, inputs, config=config | changes
        )
        == expected
    )


@pytest.mark.parametrize("fork", ["fusaka", "glamsterdam"])
def test_sampling_count_rejected_before_replay(fork: str) -> None:
    # Even a malformed anchor cannot mask a failed selection.
    with raises(
        consensus.ForkChoiceError, "custody group count 129 exceeds the number of groups"
    ) as caught:
        consensus.fork_choice_with_sampling(0, 129, "minimal", fork, b"", b"", [])
    assert caught.value.code == 0


def test_sampling_before_fulu() -> None:
    with raises(consensus.ForkChoiceError, "sampling needs Fulu or later") as caught:
        consensus.fork_choice_with_sampling(0, 4, "minimal", "pectra", b"", b"", [])
    assert caught.value.code == 0


_ENVELOPE = (
    FILES
    / "minimal/gloas/fork_choice/on_execution_payload_envelope/pyspec_tests"
    / "on_execution_payload_envelope_valid"
)


def test_gloas_sampling_without_blobs() -> None:
    # The pinned bid has no commitments, so a bare envelope suffices.
    steps = yaml_values.load(_ENVELOPE / "steps.yaml")
    envelope = _read(_ENVELOPE, as_str(steps, 4, "execution_payload"))
    inputs: list[consensus.ForkChoiceStep] = [
        ("tick", as_int(steps, 0, "tick")),
        ("block", _read(_ENVELOPE, as_str(steps, 2, "block"))),
        # An explicit empty list reports an unavailable source, even for a bid without blobs.
        ("execution_payload_with_columns", envelope, []),
        ("execution_payload", envelope),
    ]
    tick, block, unavailable, accepted = consensus.fork_choice_with_sampling(
        0,
        4,
        "minimal",
        "glamsterdam",
        _read(_ENVELOPE, "anchor_state"),
        _read(_ENVELOPE, "anchor_block"),
        inputs,
        config=replacements(as_object(yaml_values.load(_ENVELOPE / "config.yaml")), "minimal"),
    )
    assert tick == block == accepted == [None]
    (error,) = unavailable
    assert isinstance(error, consensus.ForkChoiceError) and error.code == 32


def test_gloas_envelope_sampling() -> None:
    # Add one commitment to the bid in the pinned slot 1 case.
    # The changed block and envelope need new roots, so skip their signature checks.
    fork = "glamsterdam"
    steps = yaml_values.load(_ENVELOPE / "steps.yaml")
    state, anchor = _read(_ENVELOPE, "anchor_state"), _read(_ENVELOPE, "anchor_block")
    config = replacements(as_object(yaml_values.load(_ENVELOPE / "config.yaml")), "minimal")
    signed = consensus.api_json(
        "minimal", fork, "SignedBeaconBlock", _read(_ENVELOPE, as_str(steps, 2, "block"))
    )
    blob, cells, proofs = _kzg_case(2)
    message = as_object(signed, "message")
    bid = as_object(message, "body", "signed_execution_payload_bid", "message")
    bid["blob_kzg_commitments"] = ["0x" + blob_to_kzg_commitment(blob).hex()]
    block = consensus.api_ssz("minimal", fork, "BeaconBlock", message)
    state_root = consensus.compute_new_state_root(
        "minimal", fork, state, block, verify=False, config=config
    )
    message["state_root"] = "0x" + state_root.hex()
    block = consensus.api_ssz("minimal", fork, "SignedBeaconBlock", signed)
    root = as_str(consensus.api_block_query("minimal", fork, block, "root"), "data", "root")
    payload = consensus.api_json(
        "minimal",
        fork,
        "SignedExecutionPayloadEnvelope",
        _read(_ENVELOPE, as_str(steps, 4, "execution_payload")),
    )
    as_object(payload, "message")["beacon_block_root"] = root
    envelope = consensus.api_ssz("minimal", fork, "SignedExecutionPayloadEnvelope", payload)

    # Node 0 selects these groups, as test_sampling_minimum in test_custody.py computes.
    # The minimal preset has one column per group, with the index of the group.
    columns = consensus.get_data_column_sidecars_from_block(
        "minimal", fork, block, [(cells, proofs)]
    )
    selected = [columns[i] for i in (1, 17, 19, 42, 75, 87, 102, 117)]
    # Swap two proofs without changing the indices, cells or block root.
    proofs[0], proofs[1] = proofs[1], proofs[0]
    bad = consensus.get_data_column_sidecars_from_block("minimal", fork, block, [(cells, proofs)])
    start: list[consensus.ForkChoiceStep] = [("tick", as_int(steps, 0, "tick")), ("block", block)]
    bare: consensus.ForkChoiceStep = ("execution_payload", envelope)
    # The default replay still accepts the original step without any sidecars.
    assert consensus.fork_choice("minimal", fork, state, anchor, [*start, bare], False, config) == [
        [None],
        [None],
        [None],
    ]
    # Without a node, the replay checks only the columns that the step supplies.
    partial: consensus.ForkChoiceStep = ("execution_payload_with_columns", envelope, selected[1:])
    assert consensus.fork_choice(
        "minimal", fork, state, anchor, [*start, partial], False, config
    ) == [
        [None],
        [None],
        [None],
    ]

    # Two consecutive partial answers cover all indices together, but neither suffices alone.
    read: consensus.ForkChoiceStep = ("checks", (False, True, None))
    inputs: list[consensus.ForkChoiceStep] = [
        *start,
        ("execution_payload_with_columns", envelope, selected[1:]),
        ("execution_payload_with_columns", envelope, selected[:1]),
        read,
        ("execution_payload_with_columns", envelope, [bad[1], *selected[1:]]),
        # Column 0 is outside the selection, but replay also checks each supplied column.
        ("execution_payload_with_columns", envelope, [bad[0], *selected]),
        read,
        ("execution_payload_with_columns", envelope, selected),
        read,
        bare,
        read,
    ]
    (
        tick,
        block_step,
        missing,
        complement,
        after_missing,
        invalid,
        extra,
        after_invalid,
        accepted,
        after_success,
        no_columns,
        after_retry,
    ) = consensus.fork_choice_with_sampling(
        0, 4, "minimal", fork, state, anchor, inputs, verify=False, config=config
    )
    assert tick == block_step == accepted == [None]
    for result in (missing, complement, no_columns):
        (error,) = result
        assert isinstance(error, consensus.ForkChoiceError) and error.code == 32
    assert str(missing[0]) == f"the sampled columns of the block {root} are not available"
    for result in (invalid, extra):
        (error,) = result
        assert isinstance(error, consensus.ForkChoiceError) and error.code == 33
    # An invalid verdict judges the payload of the next envelope, so a complete step still fails.
    verdict: consensus.ForkChoiceStep = ("payload", ("INVALID", None))
    judged: list[consensus.ForkChoiceStep] = [
        *start,
        verdict,
        ("execution_payload_with_columns", envelope, selected),
        read,
    ]
    _, _, verdict_step, rejected, after_verdict = consensus.fork_choice_with_sampling(
        0, 4, "minimal", fork, state, anchor, judged, verify=False, config=config
    )
    assert verdict_step == [None]
    (error,) = rejected
    assert isinstance(error, consensus.ForkChoiceError) and error.code == 10
    assert "invalidExecutionPayload" in str(error)
    # The full leaf appears only on success. A later failure keeps that verified payload.
    for result, statuses in (
        (after_missing, [0]),
        (after_invalid, [0]),
        (after_success, [0, 1]),
        (after_retry, [0, 1]),
        (after_verdict, [0]),
    ):
        (store,) = result
        assert isinstance(store, dict) and consensus.is_store_read(store)
        leaves = store["viable_for_head_roots_and_weights"]
        assert leaves is not None
        assert sorted((leaf["root"], leaf["payload_status"]) for leaf in leaves) == [
            (_hex(root), status) for status in statuses
        ]


def test_anchor_state_mismatch():
    # The anchor block must commit to the anchor state; its state root sits at bytes 48 to 80.
    case = next((FILES / "minimal" / "altair").rglob("steps.yaml")).parent
    block = bytearray(_read(case, "anchor_block"))
    state_root = bytes(block[48:80])
    block[48] ^= 1
    message = (
        f"fork choice: expected the anchor state root 0x{state_root.hex()}, "
        f"got the block's state root 0x{bytes(block[48:80]).hex()}"
    )
    with raises(consensus.ForkChoiceError, message) as info:
        consensus.fork_choice("minimal", "altair", _read(case, "anchor_state"), bytes(block), [])
    assert info.value.code == 1


# A case with blocks at slots 1, 2 and 3, each built on the one before.
_CARRIED_CASE = (
    FILES / "minimal/altair/fast_confirmation/current_epoch/pyspec_tests/fcr_current_epoch_02"
)


def _state_root(signed: dict[str, Any], state: bytes) -> bytes:
    """The root of the state after a signed block."""
    encoded = consensus.api_ssz("minimal", "altair", "BeaconBlock", signed["message"])
    return consensus.compute_new_state_root("minimal", "altair", state, encoded, verify=False)


def _sealed(signed: dict[str, Any], state: bytes, admitted: bool) -> bytes:
    """A signed block with its true state root, or with the zero root that the store rejects."""
    root = _state_root(signed, state)
    signed["message"]["state_root"] = "0x" + (root if admitted else bytes(32)).hex()
    return consensus.api_ssz("minimal", "altair", "SignedBeaconBlock", signed)


def _carried_replay(
    voted_admitted: bool, slashed_admitted: bool
) -> tuple[
    list[list[consensus.StepRead | consensus.ForkChoiceError | None]], bytes, tuple[bytes, bytes]
]:
    """The outcomes of a vote for block 1 and of a slashing of its voters, and their state roots."""
    # The pinned slot-2 block moves onto the anchor, so block 1 stays a leaf with its own weight.
    # Its first attestation is the vote of the four validators of the slot-1 committee.
    # A copy with an unknown root follows: the transition accepts it and the fork choice rejects it.
    # The slot-3 block moves onto the slot-2 block and carries a double vote of those four.
    # Proposers in epoch 0 do not depend on the branch, so both blocks keep theirs.
    case = _CARRIED_CASE
    names = [step["block"] for step in _load(case / "steps.yaml") if "block" in step]
    anchor_state, anchor_block = _read(case, "anchor_state"), _read(case, "anchor_block")
    anchor_root = consensus.ssz_static("minimal", "altair", "BeaconBlock", anchor_block)[0]
    first = _read(case, names[0])
    first_root = _hex(names[0].removeprefix("block_"))
    voted = consensus.api_json("minimal", "altair", "SignedBeaconBlock", _read(case, names[1]))
    message = voted["message"]
    assert message["slot"] == "2"
    message["parent_root"] = "0x" + anchor_root.hex()
    good = message["body"]["attestations"][0]
    bad = {**good, "data": {**good["data"], "beacon_block_root": "0x" + "42" * 32}}
    message["body"]["attestations"] = [good, bad]
    committee = consensus.api_committees(
        "minimal", "altair", anchor_state, epoch=0, slot=1, index=0
    )["data"][0]["validators"]
    assert len(committee) == 4
    voted_block = _sealed(voted, anchor_state, True)
    encoded = consensus.api_ssz("minimal", "altair", "BeaconBlock", message)
    voted_root = consensus.ssz_static("minimal", "altair", "BeaconBlock", encoded)[0]
    state = consensus.state_transitions(
        "minimal", "altair", anchor_state, [voted_block], verify=False
    )
    voted_state_root = _state_root(voted, anchor_state)
    if not voted_admitted:
        voted_block = _sealed(voted, anchor_state, False)
    slashed = consensus.api_json("minimal", "altair", "SignedBeaconBlock", _read(case, names[2]))
    message = slashed["message"]
    assert message["slot"] == "3"
    message["parent_root"] = "0x" + voted_root.hex()
    indexed = {
        "attesting_indices": sorted(committee, key=int),
        "data": good["data"],
        "signature": good["signature"],
    }
    message["body"]["attestations"] = []
    message["body"]["attester_slashings"] = [
        {"attestation_1": indexed, "attestation_2": {**indexed, "data": bad["data"]}}
    ]
    slashed_state_root = _state_root(slashed, state)
    slashed_block = _sealed(slashed, state, slashed_admitted)
    outcomes = consensus.fork_choice(
        "minimal",
        "altair",
        anchor_state,
        anchor_block,
        [
            ("tick", 6),
            ("block", first),
            ("tick", 18),
            ("checks", (False, True, None)),
            ("block", voted_block),
            ("checks", (False, True, None)),
            ("block", slashed_block),
            ("checks", (False, True, None)),
        ],
        verify=False,
        config={"PROPOSER_SCORE_BOOST": 0},
    )
    return outcomes, first_root, (voted_state_root, slashed_state_root)


def _weight(read: consensus.StepRead | consensus.ForkChoiceError | None, root: bytes) -> int:
    """The weight of a viable leaf of the block tree, from a read of the store."""
    if not isinstance(read, dict) or not consensus.is_store_read(read):
        raise TypeError(f"expected a read of the store, got {read!r}")
    leaves = read["viable_for_head_roots_and_weights"]
    if leaves is None:
        raise TypeError("expected a read of the store with its viable leaves")
    return next(leaf["weight"] for leaf in leaves if leaf["root"] == root)


def _wrong_state_root(outcome: object, expected: bytes) -> bool:
    """Whether an outcome rejects a block whose state root is zero, not the expected root."""
    return isinstance(outcome, consensus.ForkChoiceError) and str(outcome) == (
        "the state transition fails: EthLib.Consensus.TransitionError.wrongStateRoot "
        f"0x{'00' * 32} 0x{expected.hex()}"
    )


# Four votes weigh four effective balances of 32 ETH, in Gwei.
_FOUR_VOTES = 128_000_000_000
_LATE = (
    _FULU / "on_block/pyspec_tests/on_block_attester_slashing_before_activation_slot_received_late"
)


def _late_slashing() -> tuple[bytes, dict[str, Any]]:
    """The signed slot-7 block and its slashing of the four voters in committee 0 at slot 6."""
    # The pinned Fulu case sets the EIP-8560 activation epoch to 1 and receives the block at 48 s.
    steps = yaml_values.load(_LATE / "steps.yaml")
    block = _read(_LATE, as_str(steps, 2, "block"))
    signed = consensus.api_json("minimal", "fusaka", "SignedBeaconBlock", block)
    (slashing,) = signed["message"]["body"]["attester_slashings"]
    return block, slashing


def _anchor_vote(slashing: dict[str, Any]) -> bytes:
    """The first signed vote of the slashing as a vote for the anchor."""
    first = slashing["attestation_1"]
    # Committee 0 supplies all four votes, so the aggregation bits are four ones and a delimiter.
    vote = {
        "data": first["data"],
        "signature": first["signature"],
        "aggregation_bits": "0x1f",
        "committee_bits": "0x01",
    }
    return consensus.api_ssz("minimal", "fusaka", "Attestation", vote)


@pytest.mark.parametrize(
    "second, kind, epoch, weight",
    [
        (47, "standalone_attester_slashing", 1, 0),
        (48, "standalone_attester_slashing", 1, _FOUR_VOTES),
        (48, "standalone_attester_slashing", 2**64 - 1, 0),
        (48, "attester_slashing", 1, 0),
    ],
)
def test_standalone_slashing_weight(
    second: int,
    kind: Literal["standalone_attester_slashing", "attester_slashing"],
    epoch: int,
    weight: int,
) -> None:
    # EIP-8560, Activation and End, uses the store epoch even within the gossip allowance.
    # The raw step runs the handler as the fork choice fixture format requires.
    # At 47 s, a clock allowance of 1000 ms already reaches epoch 1, but the store epoch does not.
    config = {"ATTESTER_SLASHINGS_DISABLED_EPOCH": epoch, "MAXIMUM_GOSSIP_CLOCK_DISPARITY": 1000}
    case = ("minimal", "fusaka", _read(_LATE, "anchor_state"), _read(_LATE, "anchor_block"))
    _, slashing = _late_slashing()
    evidence = consensus.api_ssz("minimal", "fusaka", "AttesterSlashing", slashing)
    root = _hex(slashing["attestation_1"]["data"]["beacon_block_root"])
    read: consensus.ForkChoiceStep = ("checks", (False, True, None))
    steps: list[consensus.ForkChoiceStep] = [
        ("tick", second),
        ("attestation", _anchor_vote(slashing)),
        read,
        (kind, evidence),
        ("tick", 54),
        read,
    ]
    tick, voted, before, received, later, after = consensus.fork_choice(*case, steps, config=config)
    assert tick == voted == received == later == [None]
    assert _weight(before[0], root) == _FOUR_VOTES
    assert _weight(after[0], root) == weight
    if weight == _FOUR_VOTES:
        control = consensus.fork_choice(*case, steps[:3] + steps[4:], config=config)
        assert after == control[-1]
        sampled = consensus.fork_choice_with_sampling(0, 4, *case, steps, config=config)
        assert sampled[-1] == after
    debug = consensus.api_fork_choice(*case, steps, config=config)
    (node,) = debug["data"]["fork_choice_nodes"]
    assert int(node["weight"]) == weight


def test_standalone_slashing_before_late_block() -> None:
    # The paused step keeps its position, then the same evidence runs under the block's slot.
    case = ("minimal", "fusaka", _read(_LATE, "anchor_state"), _read(_LATE, "anchor_block"))
    config = replacements(as_object(yaml_values.load(_LATE / "config.yaml")), "minimal")
    block, slashing = _late_slashing()
    evidence = consensus.api_ssz("minimal", "fusaka", "AttesterSlashing", slashing)
    steps: list[consensus.ForkChoiceStep] = [
        ("tick", 48),
        ("attestation", _anchor_vote(slashing)),
        ("standalone_attester_slashing", evidence),
        ("block", block),
    ]
    outcomes = consensus.fork_choice(*case, steps, config=config)
    assert outcomes == [[None], [None], [None], [None, None]]
    genesis = slashing["attestation_1"]["data"]["beacon_block_root"]
    debug = consensus.api_fork_choice(*case, steps, config=config)
    nodes = debug["data"]["fork_choice_nodes"]
    assert next(n["weight"] for n in nodes if n["block_root"] == genesis) == "0"
    quiet, changed = consensus.api_chain_event_batches(
        *case, steps, counts=[2, 3, 4], genesis_root=_hex(genesis), config=config
    )
    assert quiet == []
    assert [topic for topic, _ in changed] == ["head_v2"]
    assert (
        consensus.api_chain_events(*case, steps, first=3, genesis_root=_hex(genesis), config=config)
        == changed
    )


@pytest.mark.parametrize("fork", ["electra", "fulu", "gloas"])
def test_standalone_slashing_pause_starts_at_fulu(fork: str) -> None:
    # Repeating one signed vote cannot prove a double vote, so the raw handler gives code 21.
    _, slashing = _late_slashing()
    slashing["attestation_2"] = slashing["attestation_1"]
    data = consensus.api_ssz("minimal", "fusaka", "AttesterSlashing", slashing)
    case = next((FILES / "minimal" / fork / "fork_choice/get_head").rglob("steps.yaml")).parent
    arrival, raw = consensus.fork_choice(
        "minimal",
        FORKS[fork],
        _read(case, "anchor_state"),
        _read(case, "anchor_block"),
        [("standalone_attester_slashing", data), ("attester_slashing", data)],
        config={"ATTESTER_SLASHINGS_DISABLED_EPOCH": 0},
    )
    assert isinstance(raw[0], consensus.ForkChoiceError) and raw[0].code == 21
    if fork == "electra":
        assert isinstance(arrival[0], consensus.ForkChoiceError) and arrival[0].code == 21
    else:
        assert arrival == [None]


def test_rejected_block_runs_no_carried_handlers():
    # Had the carried votes run, block 1 would weigh 128 ETH.
    outcomes, first, (voted_root, _) = _carried_replay(voted_admitted=False, slashed_admitted=True)
    assert outcomes[4] == [outcomes[4][0]]
    assert _wrong_state_root(outcomes[4][0], voted_root)
    assert _weight(outcomes[5][0], first) == 0
    # Had the carried slashing run, block 1 would weigh nothing.
    outcomes, first, (_, slashed_root) = _carried_replay(
        voted_admitted=True, slashed_admitted=False
    )
    assert outcomes[4][:2] == [None, None]
    assert _weight(outcomes[5][0], first) == _FOUR_VOTES
    assert outcomes[6] == [outcomes[6][0]]
    assert _wrong_state_root(outcomes[6][0], slashed_root)
    assert _weight(outcomes[7][0], first) == _FOUR_VOTES


def test_carried_handlers_commit_independently():
    outcomes, first, _ = _carried_replay(voted_admitted=True, slashed_admitted=True)
    read = outcomes[3][0]
    assert isinstance(read, dict)
    assert outcomes[3] == [{**read}]
    assert _weight(outcomes[3][0], first) == 0
    # The vote for an unknown block fails after the good vote, which keeps its weight.
    assert len(outcomes[4]) == 3
    assert outcomes[4][:2] == [None, None]
    assert isinstance(outcomes[4][2], consensus.ForkChoiceError)
    assert outcomes[4][2].code == 2  # unknownBlock
    assert _weight(outcomes[5][0], first) == _FOUR_VOTES
    # Slashing the four voters removes their weight.
    assert outcomes[6] == [None, None]
    assert _weight(outcomes[7][0], first) == 0


def test_carried_handlers_run_on_each_receipt():
    # Adapt the pinned slot-7 block, which carries two slot-6 votes, and keep its true state root.
    # The transition accepts a vote for an unknown root, and the fork choice rejects it.
    case = _CARRIED_CASE
    name = "block_0x0431ca898066abec9f55aa1bd0e701d14292bd6010a2e747debea04e911ff273"
    steps = _load(case / "steps.yaml")
    index = next(i for i, step in enumerate(steps) if step.get("block") == name)
    anchor_state, anchor_block = _read(case, "anchor_state"), _read(case, "anchor_block")
    signed = consensus.api_json("minimal", "altair", "SignedBeaconBlock", _read(case, name))
    message = signed["message"]
    message["body"]["attestations"][0]["data"]["beacon_block_root"] = "0x" + "42" * 32
    prior = [_read(case, step["block"]) for step in steps[:index] if "block" in step]
    state = consensus.state_transitions("minimal", "altair", anchor_state, prior, verify=False)
    block = _sealed(signed, state, True)
    encoded = consensus.api_ssz("minimal", "altair", "BeaconBlock", message)
    root = consensus.ssz_static("minimal", "altair", "BeaconBlock", encoded)[0]
    inputs = [one for step in steps[:index] for one in _inputs(case, step)]
    good_vote = consensus.api_ssz(
        "minimal", "altair", "Attestation", message["body"]["attestations"][1]
    )
    # A known block is admitted again, and its carried operations run again.
    # At epoch 3 the slot-6 vote is stale on the wire, but a vote from a block skips that check.
    outcomes = consensus.fork_choice(
        "minimal",
        "altair",
        anchor_state,
        anchor_block,
        [
            *inputs,
            ("block", block),
            ("block", block),
            ("checks", False),
            ("tick", 144),
            ("block", block),
            ("attestation", good_vote),
        ],
        verify=False,
    )
    for group in [outcomes[-6], outcomes[-5], outcomes[-2]]:
        assert len(group) == 3
        assert group[0] is None
        assert isinstance(group[1], consensus.ForkChoiceError)
        assert group[1].code == 2  # unknownBlock
        assert group[2] is None
    assert len(outcomes[-1]) == 1
    assert isinstance(outcomes[-1][0], consensus.ForkChoiceError)
    read = outcomes[-4][0]
    assert isinstance(read, dict)
    assert consensus.is_store_read(read)
    head = read["head"]
    assert head["slot"] == 7
    assert head["root"] == root


def test_fast_confirmation_discount_bound():
    # The vector has blocks at slots 1 and 2, none at slots 3 to 6, and votes for block 2.
    case = (
        FILES
        / "minimal/altair/fast_confirmation/empty_slots/pyspec_tests"
        / "fcr_slot_head_tracking_during_empty_slots"
    )
    steps = _load(case / "steps.yaml")
    anchor_state = _read(case, "anchor_state")
    anchor_block = _read(case, "anchor_block")
    blocks = [_read(case, step["block"]) for step in steps if "block" in step]
    state = consensus.state_transitions("minimal", "altair", anchor_state, blocks, verify=False)
    # A signed block is the offset of its message, its 96-byte signature, then the message.
    prefix, message = blocks[0][:100], blocks[0][100:]
    parent_root = consensus.ssz_static("minimal", "altair", "BeaconBlock", blocks[-1][100:])[0]
    parent_slot, child_slot = 2, 7
    # A slot of the minimal preset lasts 6 seconds.
    seconds_per_slot = 6
    pre_state = consensus.process_slots("minimal", "altair", state, child_slot - parent_slot)
    # The minimal genesis has 64 validators.
    proposer = next(
        index for index in range(64) if consensus.is_proposer("minimal", "altair", pre_state, index)
    )
    # Add a child at slot 7, reusing the first block's body and skipping signature checks.
    # The message holds its slot, its proposer, its parent root and its state root, then its body.
    child = bytearray(message)
    child[:8] = child_slot.to_bytes(8, "little")
    child[8:16] = proposer.to_bytes(8, "little")
    child[16:48] = parent_root
    child[48:80] = consensus.compute_new_state_root(
        "minimal", "altair", state, bytes(child), verify=False
    )
    child_root = consensus.ssz_static("minimal", "altair", "BeaconBlock", bytes(child))[0]
    # Moved to slot 7, the full votes of slot 6 come from the committees of slot 7, for the child.
    # An attestation holds the offset of its bits, then its slot, its index and its block root.
    attestations: list[consensus.ForkChoiceStep] = []
    for step in steps:
        if "attestation" not in step:
            continue
        vote = bytearray(_read(case, step["attestation"]))
        if int.from_bytes(vote[4:12], "little") == child_slot - 1:
            vote[4:12] = child_slot.to_bytes(8, "little")
            vote[20:52] = child_root
            attestations.append(("attestation", bytes(vote)))
    assert len(attestations) == 2
    # The votes of slot 7 count from slot 8 on, so the clock reaches slot 8 before it moves back.
    inputs: list[consensus.ForkChoiceStep] = [one for step in steps for one in _inputs(case, step)]
    inputs += [("block", prefix + bytes(child)), ("tick", 8 * seconds_per_slot), *attestations]

    def confirm(
        current_slot: int, boost: int = 0
    ) -> list[consensus.StepRead | consensus.ForkChoiceError | None]:
        """The outcomes of the steps, with the clock set back to a slot, then a confirmation."""
        outcomes = consensus.fork_choice(
            "minimal",
            "altair",
            anchor_state,
            anchor_block,
            [*inputs, ("tick", current_slot * seconds_per_slot), ("fast_confirmation", None)],
            verify=False,
            config={"CONFIRMATION_BYZANTINE_THRESHOLD": 0, "PROPOSER_SCORE_BOOST": boost},
        )
        assert len(outcomes) == len(inputs) + 2
        assert all(
            outcome is None or isinstance(outcome, dict)
            for group in outcomes[:-1]
            for outcome in group
        )
        assert len(outcomes[-1]) == 1
        return [group[0] for group in outcomes]

    # With no adversary and no boost, the threshold is half of the maximum minus the discount.
    # A slot holds 8 validators of 32 ETH, so the votes of slots 3 to 6 give a 1024 ETH discount.
    # At slot 7 the maximum is the weight of slots 3 to 6, 1024 ETH: equality is valid.
    confirmation = confirm(7)[-1]
    assert isinstance(confirmation, dict)
    assert not consensus.is_store_read(confirmation)
    assert confirmation["confirmed_root"] == child_root
    # At slot 6 the child is from the future, and the maximum is the 768 ETH of slots 3 to 5.
    # Only a clock that moves back reaches such a store.
    error = confirm(6)[-1]
    assert isinstance(error, consensus.ForkChoiceError)
    assert error.code == 53
    assert str(error) == (
        f"the support discount of the block 0x{child_root.hex()} "
        "exceeds the committee weight since its parent"
    )
    # A boost of a full committee, 256 ETH, lifts the bound to the discount; the maximum stays.
    boosted = confirm(6, 100)[-1]
    assert isinstance(boosted, consensus.ForkChoiceError)
    assert boosted.code == 53
