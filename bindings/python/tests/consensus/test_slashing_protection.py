"""The slashing protection of EIP-3076 against its conditions and the interchange tests."""

import json
from pathlib import Path

import pytest

import archives
from ethlib import JsonValue, consensus
from json_values import as_bool, as_list, as_object, as_str, load, parse
from raising import raises

ERROR = consensus.SlashingProtectionError

# The Lean name of the error type, which each message starts with.
FAULT = "EthLib.Consensus.SlashingProtectionError"

GVR = "0x" + "04" * 32
KEY = "0x" + "a1" * 48
OTHER_KEY = "0x" + "b2" * 48
ROOT_A = "0x" + "aa" * 32
ROOT_B = "0x" + "bb" * 32


def interchange(data: list[JsonValue], root: str = GVR, version: str = "5") -> bytes:
    """The JSON text of an interchange file."""
    metadata = {"interchange_format_version": version, "genesis_validators_root": root}
    return json.dumps({"metadata": metadata, "data": data}).encode()


def entry(
    pubkey: str = KEY,
    blocks: list[JsonValue] | None = None,
    attestations: list[JsonValue] | None = None,
) -> dict[str, JsonValue]:
    return {
        "pubkey": pubkey,
        "signed_blocks": blocks or [],
        "signed_attestations": attestations or [],
    }


def block(slot: int, root: str | None = None) -> dict[str, JsonValue]:
    record: dict[str, JsonValue] = {"slot": str(slot)}
    if root is not None:
        record["signing_root"] = root
    return record


def vote(source: int, target: int, root: str | None = None) -> dict[str, JsonValue]:
    record: dict[str, JsonValue] = {"source_epoch": str(source), "target_epoch": str(target)}
    if root is not None:
        record["signing_root"] = root
    return record


def _bytes(text: str) -> bytes:
    return bytes.fromhex(text.removeprefix("0x"))


def _root(text: str) -> str:
    """A root as the message of an error prints it: lowercase hex behind `0x`."""
    return "0x" + _bytes(text).hex()


# ---- Reading and writing the file ----------------------------------------------------------------


def test_read_writes_the_file_again():
    # Upper-case hex, a field that the format does not name, and a record without a root.
    text = json.dumps(
        {
            "metadata": {
                "interchange_format_version": "5",
                "genesis_validators_root": GVR,
            },
            "data": [
                {
                    **entry(
                        KEY.upper().replace("0X", "0x"),
                        blocks=[block(9, ROOT_A), block(3)],
                        attestations=[vote(1, 2)],
                    ),
                    "comment": "ignored",
                }
            ],
        }
    ).encode()
    written = json.loads(consensus.read_slashing_interchange(text))
    assert written == json.loads(
        interchange([entry(blocks=[block(9, ROOT_A), block(3)], attestations=[vote(1, 2)])])
    )


@pytest.mark.parametrize(
    ("text", "code", "message"),
    [
        (b"\xff", 0, "the interchange is not UTF-8"),
        (b"{", 0, "the interchange is not JSON"),
        (interchange([], version="4"), 2, f'{FAULT}.version "4"'),
        (b'{"data": []}', 1, f'{FAULT}.field ".metadata"'),
        (
            interchange([], root="0x" + "04" * 31),
            1,
            f'{FAULT}.field ".metadata.genesis_validators_root"',
        ),
        (
            interchange([entry(pubkey="0x" + "a1" * 47)]),
            1,
            f'{FAULT}.field ".data[0].pubkey"',
        ),
        (
            interchange([entry(blocks=[block(1, "0x" + "aa" * 33)])]),
            1,
            f'{FAULT}.field ".data[0].signed_blocks[0].signing_root"',
        ),
        (
            interchange([entry(blocks=[{"slot": "01"}])]),
            1,
            f'{FAULT}.field ".data[0].signed_blocks[0].slot"',
        ),
        (
            interchange([entry(blocks=[{"slot": str(2**64)}])]),
            1,
            f'{FAULT}.field ".data[0].signed_blocks[0].slot"',
        ),
        (
            interchange([entry(blocks=[{"slot": 1}])]),
            1,
            f'{FAULT}.field ".data[0].signed_blocks[0].slot"',
        ),
        (
            interchange([entry(attestations=[{"source_epoch": "1"}])]),
            1,
            f'{FAULT}.field ".data[0].signed_attestations[0].target_epoch"',
        ),
        (
            interchange([{"pubkey": KEY, "signed_blocks": []}]),
            1,
            f'{FAULT}.field ".data[0].signed_attestations"',
        ),
    ],
    ids=[
        "utf8",
        "json",
        "version",
        "metadata",
        "root",
        "pubkey",
        "signing root",
        "leading zero",
        "too large",
        "number",
        "target",
        "attestations",
    ],
)
def test_read_rejected(text: bytes, code: int, message: str):
    with raises(ERROR, message) as info:
        consensus.read_slashing_interchange(text)
    assert info.value.code == code


def test_import_keeps_independent_limits():
    held = interchange([entry(blocks=[block(1, ROOT_A)], attestations=[vote(9, 10, ROOT_A)])])
    file = interchange(
        [entry(blocks=[block(100, ROOT_B)], attestations=[vote(7, 20, ROOT_B)]), entry(OTHER_KEY)]
    )
    merged = json.loads(consensus.import_slashing_interchange(held, file))
    # Source 9 comes from the held vote and target 20 from the file; no limit keeps a signing root.
    assert merged == json.loads(
        interchange([entry(blocks=[block(100)], attestations=[vote(9, 20)]), entry(OTHER_KEY)])
    )


def test_import_refuses_another_chain():
    # The case `wrong_genesis_validators_root` of the interchange tests, with its two roots.
    held = interchange([], root="0x" + "00" * 31 + "01")
    file = interchange([], root="0x" + "00" * 32)
    # The message names the expected root, the one held, then the root of the file.
    message = f"{FAULT}.wrongChain 0x{'00' * 31}01 0x{'00' * 32}"
    with raises(ERROR, message) as info:
        consensus.import_slashing_interchange(held, file)
    assert info.value.code == 8


def test_import_refuses_the_gap_and_boundary_repeat():
    held = interchange([entry(blocks=[block(10, ROOT_A)])])
    file = interchange([entry(blocks=[block(100, ROOT_B)])])
    record = consensus.import_slashing_interchange(held, file)
    with raises(ERROR, f"{FAULT}.blockSlotTooLow 50 100") as info:
        consensus.check_block_signing(record, _bytes(KEY), 50, _bytes(ROOT_A))
    assert info.value.code == 4
    # The imported boundary has no root, so even its original block cannot be repeated.
    with raises(ERROR, f"{FAULT}.slashableBlock 100") as info:
        consensus.check_block_signing(record, _bytes(KEY), 100, _bytes(ROOT_B))
    assert info.value.code == 3
    consensus.check_block_signing(record, _bytes(KEY), 101, _bytes(ROOT_A))


VOTE_LIMITS = (
    interchange([entry(attestations=[vote(9, 10, ROOT_A)])]),
    interchange([entry(attestations=[vote(7, 20, ROOT_B)])]),
)


@pytest.mark.parametrize(
    ("source", "target", "code", "message"),
    [
        (8, 19, 6, f"{FAULT}.sourceEpochTooLow 8 9"),
        (9, 19, 7, f"{FAULT}.targetEpochTooLow 19 20"),
        (9, 20, 5, f"{FAULT}.slashableAttestation 9 20"),
    ],
    ids=["source", "target", "double"],
)
def test_import_refuses_below_vote_limits(source: int, target: int, code: int, message: str):
    record = consensus.import_slashing_interchange(*VOTE_LIMITS)
    with raises(ERROR, message) as info:
        consensus.check_attestation_signing(record, _bytes(KEY), source, target, _bytes(ROOT_B))
    assert info.value.code == code


def test_import_accepts_above_vote_limits():
    record = consensus.import_slashing_interchange(*VOTE_LIMITS)
    consensus.check_attestation_signing(record, _bytes(KEY), 9, 21, _bytes(ROOT_A))


def test_import_coalesces_duplicate_keys_and_keeps_empty_lists():
    file = interchange(
        [
            entry(blocks=[block(3, ROOT_A)], attestations=[vote(12, 13, ROOT_A)]),
            entry(OTHER_KEY),
            entry(blocks=[block(8, ROOT_B)], attestations=[vote(10, 15, ROOT_B)]),
        ]
    )
    record = consensus.import_slashing_interchange(interchange([]), file)
    assert json.loads(record) == json.loads(
        interchange([entry(blocks=[block(8)], attestations=[vote(12, 15)]), entry(OTHER_KEY)])
    )
    assert json.loads(consensus.import_slashing_interchange(record, file)) == json.loads(record)
    assert json.loads(consensus.import_slashing_interchange(record, interchange([]))) == json.loads(
        record
    )
    assert json.loads(consensus.import_slashing_interchange(interchange([]), interchange([]))) == (
        json.loads(interchange([]))
    )


def test_import_limits_survive_reload_and_checked_recording():
    record = interchange([entry(blocks=[block(10)], attestations=[vote(1, 2)])])
    # The greatest file comes second, so a later import that dropped the held limits would show.
    for slot, source, target in [(100, 9, 20), (200, 10, 30), (50, 7, 15)]:
        file = interchange(
            [entry(blocks=[block(slot, ROOT_A)], attestations=[vote(source, target)])]
        )
        record = consensus.import_slashing_interchange(record, file)
        record = consensus.read_slashing_interchange(record)
    assert json.loads(record) == json.loads(
        interchange([entry(blocks=[block(200)], attestations=[vote(10, 30)])])
    )
    consensus.check_block_signing(record, _bytes(KEY), 201, _bytes(ROOT_A))
    record = consensus.record_block_signing(record, _bytes(KEY), 201, _bytes(ROOT_A))
    consensus.check_attestation_signing(record, _bytes(KEY), 10, 31, _bytes(ROOT_A))
    record = consensus.record_attestation_signing(record, _bytes(KEY), 10, 31, _bytes(ROOT_A))
    # A recorded message keeps its signing root, so it may be signed again.
    consensus.check_block_signing(record, _bytes(KEY), 201, _bytes(ROOT_A))
    consensus.check_attestation_signing(record, _bytes(KEY), 10, 31, _bytes(ROOT_A))
    # The rootless limits are still held: each conflicts with a new message at its slot or target.
    with raises(ERROR, f"{FAULT}.slashableBlock 200") as info:
        consensus.check_block_signing(record, _bytes(KEY), 200, _bytes(ROOT_B))
    assert info.value.code == 3
    with raises(ERROR, f"{FAULT}.slashableAttestation 10 30") as info:
        consensus.check_attestation_signing(record, _bytes(KEY), 10, 30, _bytes(ROOT_B))
    assert info.value.code == 5


# ---- The conditions on blocks --------------------------------------------------------------------


def _check_block(record: list[JsonValue], slot: int, root: str = ROOT_A, key: str = KEY) -> None:
    consensus.check_block_signing(interchange(record), _bytes(key), slot, _bytes(root))


@pytest.mark.parametrize(
    ("record", "slot", "root"),
    [
        ([], 0, ROOT_A),
        ([entry(blocks=[block(5, ROOT_A)])], 6, ROOT_B),
        # A repeat of a recorded block may be signed again.
        ([entry(blocks=[block(5, ROOT_A)])], 5, ROOT_A),
        # The blocks of another key do not count.
        ([entry(OTHER_KEY, blocks=[block(5)])], 5, ROOT_A),
    ],
    ids=["empty", "later", "repeat", "other key"],
)
def test_block_signed(record: list[JsonValue], slot: int, root: str):
    _check_block(record, slot, root)


@pytest.mark.parametrize(
    ("record", "slot", "root", "code", "message"),
    [
        # Condition 1: another block of the slot, or a recorded one without a root.
        ([entry(blocks=[block(5, ROOT_A)])], 5, ROOT_B, 3, f"{FAULT}.slashableBlock 5"),
        ([entry(blocks=[block(5)])], 5, ROOT_A, 3, f"{FAULT}.slashableBlock 5"),
        # Condition 2: a slot at most the least recorded slot.
        (
            [entry(blocks=[block(5, ROOT_A), block(9, ROOT_B)])],
            4,
            ROOT_B,
            4,
            f"{FAULT}.blockSlotTooLow 4 5",
        ),
        # The least slot reads every entry of the key.
        (
            [entry(blocks=[block(9, ROOT_A)]), entry(blocks=[block(3)])],
            2,
            ROOT_B,
            4,
            f"{FAULT}.blockSlotTooLow 2 3",
        ),
    ],
    ids=["other root", "no root", "below", "two entries"],
)
def test_block_refused(record: list[JsonValue], slot: int, root: str, code: int, message: str):
    with raises(ERROR, message) as info:
        _check_block(record, slot, root)
    assert info.value.code == code


def test_recorded_block_refuses_another_block_of_its_slot():
    record = consensus.record_block_signing(interchange([]), _bytes(KEY), 7, _bytes(ROOT_A))
    consensus.check_block_signing(record, _bytes(KEY), 7, _bytes(ROOT_A))
    with raises(ERROR, f"{FAULT}.slashableBlock 7") as info:
        consensus.check_block_signing(record, _bytes(KEY), 7, _bytes(ROOT_B))
    assert info.value.code == 3


# ---- The conditions on votes ---------------------------------------------------------------------


def _check_vote(record: list[JsonValue], source: int, target: int, root: str = ROOT_A) -> None:
    consensus.check_attestation_signing(
        interchange(record), _bytes(KEY), source, target, _bytes(root)
    )


@pytest.mark.parametrize(
    ("record", "source", "target", "root"),
    [
        ([], 0, 0, ROOT_A),
        ([entry(attestations=[vote(2, 3, ROOT_A)])], 3, 4, ROOT_B),
        ([entry(attestations=[vote(2, 3, ROOT_A)])], 2, 3, ROOT_A),
    ],
    ids=["empty", "later", "repeat"],
)
def test_vote_signed(record: list[JsonValue], source: int, target: int, root: str):
    _check_vote(record, source, target, root)


@pytest.mark.parametrize(
    ("record", "source", "target", "root", "code", "message"),
    [
        # Condition 3: a double vote, by root or without a recorded root, and the two surrounds.
        (
            [entry(attestations=[vote(2, 5, ROOT_A)])],
            3,
            5,
            ROOT_B,
            5,
            f"{FAULT}.slashableAttestation 3 5",
        ),
        (
            [entry(attestations=[vote(2, 5)])],
            2,
            5,
            ROOT_A,
            5,
            f"{FAULT}.slashableAttestation 2 5",
        ),
        (
            [entry(attestations=[vote(2, 5, ROOT_A)])],
            1,
            6,
            ROOT_B,
            5,
            f"{FAULT}.slashableAttestation 1 6",
        ),
        (
            [entry(attestations=[vote(1, 9, ROOT_A)])],
            2,
            8,
            ROOT_B,
            5,
            f"{FAULT}.slashableAttestation 2 8",
        ),
        # Condition 4: a source below the least recorded source.
        (
            [entry(attestations=[vote(4, 9, ROOT_A)])],
            3,
            8,
            ROOT_B,
            6,
            f"{FAULT}.sourceEpochTooLow 3 4",
        ),
        # Condition 5: a target at most the least recorded target.
        (
            [entry(attestations=[vote(4, 9, ROOT_A), vote(4, 12, ROOT_A)])],
            4,
            8,
            ROOT_B,
            7,
            f"{FAULT}.targetEpochTooLow 8 9",
        ),
        # A record with the root but other epochs does not make a repeat.
        (
            [entry(attestations=[vote(4, 9, ROOT_A)])],
            4,
            8,
            ROOT_A,
            7,
            f"{FAULT}.targetEpochTooLow 8 9",
        ),
    ],
    ids=["double", "no root", "surrounds", "surrounded", "source", "target", "root only"],
)
def test_vote_refused(
    record: list[JsonValue], source: int, target: int, root: str, code: int, message: str
):
    with raises(ERROR, message) as info:
        _check_vote(record, source, target, root)
    assert info.value.code == code


def test_recorded_vote_refuses_a_double_vote():
    record = consensus.record_attestation_signing(
        interchange([]), _bytes(KEY), 3, 4, _bytes(ROOT_A)
    )
    with raises(ERROR, f"{FAULT}.slashableAttestation 3 4") as info:
        consensus.check_attestation_signing(record, _bytes(KEY), 3, 4, _bytes(ROOT_B))
    assert info.value.code == 5


# ---- Inputs at the boundary ----------------------------------------------------------------------

_SIGNERS = [
    lambda text, key, root: consensus.check_block_signing(text, key, 1, root),
    lambda text, key, root: consensus.check_attestation_signing(text, key, 1, 2, root),
    lambda text, key, root: consensus.record_block_signing(text, key, 1, root),
    lambda text, key, root: consensus.record_attestation_signing(text, key, 1, 2, root),
]


@pytest.mark.parametrize(
    "sign", _SIGNERS, ids=["check block", "check vote", "record block", "record vote"]
)
def test_signing_inputs_rejected(sign):
    text = interchange([])
    with raises(ERROR, "the public key is 48 bytes, not 47") as info:
        sign(text, bytes(47), bytes(32))
    assert info.value.code == 0
    with raises(ERROR, "the signing root is 32 bytes, not 31") as info:
        sign(text, bytes(48), bytes(31))
    assert info.value.code == 0
    with raises(ERROR, "the interchange is not JSON") as info:
        sign(b"[", bytes(48), bytes(32))
    assert info.value.code == 0
    with raises(ERROR, f'{FAULT}.version "4"') as info:
        sign(interchange([], version="4"), bytes(48), bytes(32))
    assert info.value.code == 2


def test_import_of_a_file_that_does_not_read():
    with raises(ERROR, "the interchange is not JSON"):
        consensus.import_slashing_interchange(interchange([]), b"")
    with raises(ERROR, f'{FAULT}.version "4"') as info:
        consensus.import_slashing_interchange(interchange([], version="4"), interchange([]))
    assert info.value.code == 2


# ---- The interchange tests -----------------------------------------------------------------------

# The interchange tests of EIP-3076, read from the source archive.
#
# Repository: eth-clients/slashing-protection-interchange-tests
# Commit: bb7900688eecd287d8723154faac6addb5e63336
# Release: v5.3.0
ARCHIVE = "slashing-protection-interchange-tests@bb790068/source"
ARCHIVE_ROOT = "slashing-protection-interchange-tests-bb7900688eecd287d8723154faac6addb5e63336"
GENERATED = f"{ARCHIVE_ROOT}/tests/generated"


def _archive_cases() -> list[pytest.ParameterSet]:
    """One test per generated file of the pinned release, or a placeholder that the marker skips."""
    if archives.CACHE is None:
        # Let the archive marker report why the suite did not run.
        return [pytest.param(None, id="no archive")]
    paths = sorted((archives.unpack(ARCHIVE, GENERATED) / GENERATED).glob("*.json"))
    # An empty list would skip the test in silence, and SOUNDNESS.md names the 38 cases.
    if len(paths) != 38:
        raise LookupError(f"expected 38 interchange cases in {ARCHIVE}, found {len(paths)}")
    return [pytest.param(path, id=path.stem) for path in paths]


def _minimal(records: list[JsonValue]) -> list[JsonValue]:
    """The limits after an import: the maxima of the record held and of the file."""
    # EIP-3076, Advice for Minimal Databases.
    # Each key keeps three independent maxima.
    limits: list[JsonValue] = []
    for key in sorted({as_str(record, "pubkey") for record in records}):
        own = [record for record in records if as_str(record, "pubkey") == key]
        slots = [int(as_str(b, "slot")) for row in own for b in as_list(row, "signed_blocks")]
        votes = [v for row in own for v in as_list(row, "signed_attestations")]
        sources = [int(as_str(v, "source_epoch")) for v in votes]
        targets = [int(as_str(v, "target_epoch")) for v in votes]
        limits.append(
            entry(
                key,
                blocks=[block(max(slots))] if slots else [],
                attestations=[vote(max(sources), max(targets))] if votes else [],
            )
        )
    return limits


@pytest.mark.archive(ARCHIVE, GENERATED)
@archives.parametrize("path", _archive_cases)
def test_interchange_tests(path: Path | None) -> None:
    """Run one case against its flags, and check the minimal record after each step."""
    assert path is not None
    case = load(path)
    name, genesis_root = as_str(case, "name"), as_str(case, "genesis_validators_root")
    assert name == path.stem
    held = interchange([], genesis_root)
    records: list[JsonValue] = []

    def check_record() -> None:
        # Some cases end after the import, before any request could expose a lost record.
        assert parse(held.decode()) == parse(interchange(records, genesis_root).decode())

    for step in as_list(case, "steps"):
        file = json.dumps(as_object(step, "interchange")).encode()
        # The only import that the tests refuse is that of a file of another chain.
        if not as_bool(step, "should_succeed"):
            held_root = _root(genesis_root)
            file_root = _root(as_str(step, "interchange", "metadata", "genesis_validators_root"))
            with raises(ERROR, f"{FAULT}.wrongChain {held_root} {file_root}") as info:
                consensus.import_slashing_interchange(held, file)
            assert info.value.code == 8
            continue
        # EthLib imports even a file that contains slashable data and keeps its limits.
        held = consensus.import_slashing_interchange(held, file)
        records = _minimal(records + as_list(step, "interchange", "data"))
        check_record()
        for signing in as_list(step, "blocks"):
            expected = as_bool(signing, "should_succeed")
            pubkey, signing_root = as_str(signing, "pubkey"), as_str(signing, "signing_root")
            key, root = _bytes(pubkey), _bytes(signing_root)
            slot = int(as_str(signing, "slot"))
            try:
                consensus.check_block_signing(held, key, slot, root)
            except ERROR as error:
                # Only a refusal under condition 1 or 2 counts as a rejected block.
                assert not expected and error.code in (3, 4), (name, signing, error)
                continue
            assert expected, (name, signing)
            held = consensus.record_block_signing(held, key, slot, root)
            records.append(entry(pubkey, blocks=[block(slot, signing_root)]))
            check_record()
        for signing in as_list(step, "attestations"):
            expected = as_bool(signing, "should_succeed")
            pubkey, signing_root = as_str(signing, "pubkey"), as_str(signing, "signing_root")
            key, root = _bytes(pubkey), _bytes(signing_root)
            source = int(as_str(signing, "source_epoch"))
            target = int(as_str(signing, "target_epoch"))
            try:
                consensus.check_attestation_signing(held, key, source, target, root)
            except ERROR as error:
                # Only a refusal under condition 3, 4 or 5 counts as a rejected vote.
                assert not expected and error.code in (5, 6, 7), (name, signing, error)
                continue
            assert expected, (name, signing)
            held = consensus.record_attestation_signing(held, key, source, target, root)
            records.append(entry(pubkey, attestations=[vote(source, target, signing_root)]))
            check_record()
