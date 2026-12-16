"""Trie reads and batch writes from reference nodes built from the full pre-state map."""

import random
from time import perf_counter

import pytest

from ethlib.cryptography.keccak import keccak256
from ethlib.errors import TrieError
from ethlib.execution import trie
from ethlib.serialization import rlp
from raising import raises
from rlp_items import as_bytes, as_list
from trie_reference import Trie

PREIMAGES = {keccak256(bytes([i])): bytes([i]) for i in range(256)}
KEYS = list(PREIMAGES)
PAIRS = {key: b"v" + preimage + key[-3:] for key, preimage in list(PREIMAGES.items())[:200]}
BEFORE = Trie(PAIRS)
SAMPLE = sorted(PAIRS)[::10]
Batch = list[tuple[bytes, bytes]]


def _batches() -> list[Batch]:
    inserts = [(key, b"new" + key[1:5]) for key in KEYS[200:208] if key[0] >= 32]
    updates = [(key, b"changed" + key[3:7]) for key in KEYS[:20] if key[0] >= 32]
    deletes: Batch = []
    for nibble in (0, 1):
        group = sorted(key for key in PAIRS if key[0] >> 4 == nibble)
        assert len(group) >= 3
        deletes.extend((key, b"") for key in group[1:])
    assert len(inserts) >= 2 and len(updates) >= 2
    return [inserts, updates, deletes, deletes + inserts + updates]


def _missing(node: bytes) -> str:
    return (
        "proof does not verify: EthLib.Execution.Trie.ProofError.missingNode "
        f"(hash := some 0x{keccak256(node).hex()})"
    )


@pytest.mark.parametrize("secured", [False, True], ids=["plain", "secured"])
def test_reads_twenty_keys_from_one_proof_set(secured: bool) -> None:
    nodes = BEFORE.proof_nodes(SAMPLE)
    assert len(SAMPLE) == 20 and nodes < BEFORE.nodes()
    for key in SAMPLE:
        read = PREIMAGES[key] if secured else key
        assert trie.witness_get(BEFORE.root, read, sorted(nodes), secured=secured) == BEFORE.value(
            key
        )


def test_reads_absence_from_the_reference_proof() -> None:
    for key in (KEYS[200], KEYS[233], b"", b"short"):
        assert trie.witness_get(BEFORE.root, key, BEFORE.proof(key)) is BEFORE.value(key) is None
    empty = Trie({})
    for key in (b"", KEYS[12]):
        for nodes in ([], [b"\x80"], BEFORE.proof(key)):
            assert trie.witness_get(empty.root, key, nodes) is empty.value(key) is None


def test_read_needs_the_missing_path_node() -> None:
    shared = BEFORE.proof_nodes(SAMPLE)
    for key in (sorted(PAIRS)[1], sorted(PAIRS)[51]):
        proof = BEFORE.proof(key)
        assert proof[-1] not in shared
        complete = shared | set(proof)
        for omitted in proof:
            with raises(TrieError, _missing(omitted)) as error:
                trie.witness_get(BEFORE.root, key, sorted(complete - {omitted}))
            assert error.value.code == 101
        with raises(TrieError, _missing(proof[0])) as error:
            trie.witness_get(BEFORE.root, key, [])
        assert error.value.code == 101
        assert trie.witness_get(BEFORE.root, key, sorted(complete)) == BEFORE.value(key)


def test_reads_all_keys_with_extra_nodes() -> None:
    nodes = sorted(BEFORE.nodes(), reverse=True)
    assert len(PAIRS) == 200
    for key in PAIRS:
        assert trie.witness_get(BEFORE.root, key, nodes) == BEFORE.value(key)


@pytest.mark.parametrize("secured", [False, True])
def test_updates_each_batch_with_the_full_node_set(secured: bool) -> None:
    nodes = sorted(BEFORE.nodes())
    for writes in _batches():
        batch = tuple((PREIMAGES[key], value) for key, value in writes) if secured else writes
        assert (
            trie.witness_update(BEFORE.root, batch, nodes, secured=secured)
            == BEFORE.after(writes).root
        )


def test_updates_each_batch_with_only_proofs_and_collapse_siblings() -> None:
    for writes in _batches():
        after = BEFORE.after(writes)
        paths = BEFORE.proof_nodes(key for key, _ in writes)
        siblings = BEFORE.collapse_siblings(after)
        if any(not value for _, value in writes):
            assert siblings - paths
        minimal = paths | siblings
        assert minimal < BEFORE.nodes()
        assert trie.witness_update(BEFORE.root, writes, sorted(minimal, reverse=True)) == after.root
        for omitted in sorted(minimal):
            with raises(TrieError, _missing(omitted)) as error:
                trie.witness_update(BEFORE.root, writes, sorted(minimal - {omitted}))
            assert error.value.code == 101


def test_no_op_writes_need_only_the_written_paths() -> None:
    for size in (60, 200):
        pairs = {key: PAIRS[key] for key in KEYS[:size]}
        before = Trie(pairs)
        keep = (KEYS[size - 1], pairs[KEYS[size - 1]])
        remove = (KEYS[size], b"")
        for writes in ([remove], [keep], [remove, keep]):
            nodes = before.proof_nodes(key for key, _ in writes)
            assert nodes < before.nodes()
            assert trie.witness_update(before.root, writes, sorted(nodes)) == before.root


def test_extension_split_keeps_the_unread_hashed_branch() -> None:
    prefix = bytes.fromhex("123456789abc")
    pairs = {prefix + bytes([i << 4]): bytes([i + 1]) * 40 for i in range(4)}
    before = Trie(pairs)
    root, branch, *_ = before.proof(next(iter(pairs)))
    extension = as_list(rlp.decode(root))
    assert len(extension) == 2 and as_bytes(extension[0]) == b"\x00" + prefix
    assert as_bytes(extension[1]) == keccak256(branch) and len(as_list(rlp.decode(branch))) == 17
    for pos in (0, 5, 11):
        key = bytearray(prefix + b"\xff")
        key[pos // 2] ^= 0x10 if pos % 2 == 0 else 1
        writes = [(bytes(key), bytes([pos + 1]))]
        proof = before.proof(bytes(key))
        assert proof == [root] and branch not in proof
        assert trie.witness_update(before.root, writes, proof) == before.after(writes).root


def test_updates_inline_children_and_branch_values() -> None:
    for prefix in (b"", b"key"):
        left, right = prefix + b"\x10", prefix + b"\xa0"
        pairs = {prefix: b"v", left: b"L", right: b"R"}
        before = Trie(pairs)
        root = as_list(rlp.decode(before.proof(prefix)[0]))
        branch = as_list(root[1]) if prefix else root
        assert len(branch) == 17 and as_bytes(branch[16]) == pairs[prefix]
        assert isinstance(branch[1], list) and isinstance(branch[10], list)
        for writes in (
            [(prefix + b"\x11", b"N")],
            [(left, b"")],
            [(prefix, b"")],
            [(right, b""), (prefix, b"")],
            [(left, b""), (right, b"")],
        ):
            assert (
                trie.witness_update(before.root, writes, sorted(before.nodes()))
                == before.after(writes).root
            )


def test_inserts_from_and_deletes_to_the_empty_root() -> None:
    empty = Trie({})
    for pairs in ({b"": b"x", b"\x00": b"z"}, PAIRS):
        before = Trie(pairs)
        assert trie.witness_update(empty.root, list(pairs.items()), []) == before.root
        assert (
            trie.witness_update(before.root, [(key, b"") for key in pairs], sorted(before.nodes()))
            == empty.root
        )


def test_independent_writes_commute_without_a_temporary_collapse() -> None:
    for prefix in (b"\x32", b"\xe1\xff"):
        lost, kept, new = (prefix + bytes([i << 4]) for i in (1, 2, 3))
        pairs = {lost: b"L" * 40, kept: b"K" * 40, b"far": b"F" * 40}
        before = Trie(pairs)
        writes = [(lost, b""), (new, b"N" * 40)]
        after = before.after(writes)
        nodes = before.proof_nodes([lost, new])
        survivor = before.proof(kept)[-1]
        assert survivor not in nodes and survivor in before.collapse_siblings(
            before.after(writes[:1])
        )
        assert not before.collapse_siblings(after)
        for order in (writes, writes[::-1]):
            assert trie.witness_update(before.root, order, sorted(nodes)) == after.root


def test_last_write_to_a_repeated_key_wins() -> None:
    for key in (KEYS[11], KEYS[210]):
        other = KEYS[73]
        for values in ((b"first", b"second"), (b"x", b""), (b"", b"restored")):
            writes = [(key, values[0]), (other, b"also changed"), (key, values[1])]
            after = BEFORE.after(writes)
            nodes = BEFORE.proof_nodes([key, other]) | BEFORE.collapse_siblings(after)
            assert trie.witness_update(BEFORE.root, writes, sorted(nodes)) == after.root


def test_reference_proofs_for_prefix_keys_agree_with_the_bindings() -> None:
    for prefix in (b"", b"\x12", b"several bytes"):
        pairs = {prefix: b"v", prefix + b"x": b"1", prefix + b"xy": b"2" * 40}
        before = Trie(pairs)
        assert before.root == trie.root(list(pairs.items()))
        for key in (*pairs, prefix + b"xz", prefix + b"xyz"):
            assert trie.verify_proof(before.root, key, before.proof(key)) == pairs.get(key)


def _noncanonical_roots(key: bytes, value: bytes) -> list[bytes]:
    high, low = divmod(key[0], 16)
    leaf: list[rlp.Item] = [bytes([0x30 + low]), value]
    children: list[rlp.Item] = [b""] * 16
    children[high] = leaf
    return [rlp.encode([*children, b""]), rlp.encode([bytes([0x10 + high]), leaf])]


def test_read_accepts_decodable_noncanonical_nodes() -> None:
    for key in (b"\x97", b"\x06"):
        value = key * 40
        reference = Trie({key: value})
        for node in _noncanonical_roots(key, value):
            assert trie.witness_get(keccak256(node), key, [node]) == reference.value(key)
        path = keccak256(key)
        short = Trie({path[:1]: value})
        assert (
            trie.witness_get(short.root, key, short.proof(path), secured=True)
            is short.value(path)
            is None
        )


def test_update_accepts_decodable_noncanonical_nodes() -> None:
    for key in (b"\x97", b"\x06"):
        value = key * 40
        for node in _noncanonical_roots(key, value):
            for replacement in (b"", b"v" + key):
                writes = [(key, replacement)]
                expected = Trie({key: value}).after(writes).root
                assert trie.witness_update(keccak256(node), writes, [node]) == expected
        path = keccak256(key)
        short = Trie({path[:1]: value})
        expected = short.after([(path, b"inserted")]).root
        assert (
            trie.witness_update(short.root, [(key, b"inserted")], short.proof(path), secured=True)
            == expected
        )


def test_collapse_needs_a_sibling_encoding_at_32_bytes() -> None:
    lost, kept = b"\x12\x10", b"\x12\x20"
    for size in (31, 32, 33):
        value = b"K" * (size - 3)
        before = Trie({lost: b"L" * 40, kept: value, b"other": b"unread" * 8})
        writes = [(lost, b"")]
        after = before.after(writes)
        leaf = rlp.encode([b"\x30", value])
        assert len(leaf) == size
        paths = set(before.proof(lost))
        siblings = before.collapse_siblings(after) - paths
        assert siblings == ({leaf} if size >= 32 else set())
        assert paths | siblings < before.nodes()
        assert trie.witness_update(before.root, writes, sorted(paths | siblings)) == after.root
        if siblings:
            with raises(TrieError, _missing(leaf)) as error:
                trie.witness_update(before.root, writes, sorted(paths))
            assert error.value.code == 101


@pytest.mark.parametrize("update", [False, True], ids=["get", "update"])
def test_rejects_nodes_that_decode_node_rejects(update: bool) -> None:
    for node in (rlp.encode([b"x", b"y", b"z"]), rlp.encode([b"\x20", [b"value"]])):
        with raises(
            TrieError, "proof does not verify: EthLib.Execution.Trie.ProofError.invalidNode"
        ) as error:
            if update:
                trie.witness_update(keccak256(node), [(b"", b"x")], [node])
            else:
                trie.witness_get(keccak256(node), b"", [node])
        assert error.value.code == 105


def test_collapse_reads_a_hashed_branch_or_extension_without_its_children() -> None:
    lost = b"\x10"
    for survivors in ((b"\x20", b"\x21"), (b"\x20\x10", b"\x20\x80")):
        pairs = {key: key * 40 for key in (lost, *survivors)}
        before = Trie(pairs)
        writes = [(lost, b"")]
        after = before.after(writes)
        paths = before.proof_nodes([lost])
        _, sibling, *descendants = before.proof(survivors[0])
        decoded = as_list(rlp.decode(sibling))
        if len(survivors[0]) == 1:
            assert len(decoded) == 17
        else:
            assert len(decoded) == 2 and as_bytes(decoded[0]) == b"\x10"
        assert before.collapse_siblings(after) - paths == {sibling}
        minimal = paths | {sibling}
        assert descendants and minimal.isdisjoint(descendants) and minimal < before.nodes()
        assert trie.witness_update(before.root, writes, sorted(minimal)) == after.root
        with raises(TrieError, _missing(sibling)) as error:
            trie.witness_update(before.root, writes, sorted(paths))
        assert error.value.code == 101


@pytest.mark.parametrize(
    "pairs",
    [{b"\x00": b""}, {b"\x00": b"", b"\x00\x00": b"v"}],
    ids=["one_key", "prefix"],
)
def test_empty_prestate_value_agrees_with_full_root(pairs: dict[bytes, bytes]) -> None:
    before = Trie(pairs)
    expected = trie.root(list(pairs.items()))
    assert before.after([]).root == expected
    assert trie.witness_update(before.root, [], sorted(before.nodes())) == expected


@pytest.fixture(params=[False, True], ids=["ascending", "descending"])
def long_key(request: pytest.FixtureRequest) -> bytes:
    block = bytes(range(256))
    return (block[::-1] if request.param else block) * 32


def _check_fast_update(root: bytes, writes: Batch, nodes: list[bytes], expected: bytes) -> None:
    start = perf_counter()
    actual = trie.witness_update(root, writes, nodes, secured=False)
    elapsed = perf_counter() - start
    assert actual.hex() == expected.hex()
    assert elapsed < 0.5, f"witness_update took {elapsed:.3f} s (limit 0.500 s)"


def test_updates_800_keys_with_all_nodes_under_half_a_second() -> None:
    rng = random.Random(8025)
    pairs = {rng.randbytes(32): rng.randbytes(32) for _ in range(8000)}
    assert len(pairs) == 8000
    before = Trie(pairs)
    writes = [(key, rng.randbytes(32)) for key in rng.sample(list(pairs), 800)]
    _check_fast_update(before.root, writes, sorted(before.nodes()), before.after(writes).root)


def _branch_chain(value: bytes) -> tuple[bytes, list[bytes]]:
    nodes = [rlp.encode([b"\x20", value])]
    for level in reversed(range(4096)):
        sibling = [b"\x20" if level % 2 else b"\x30", b"\x01"]
        nodes.append(rlp.encode([sibling, *([b""] * 14), keccak256(nodes[-1]), b""]))
    return keccak256(nodes[-1]), nodes


def test_reads_4096_branch_levels_under_half_a_second() -> None:
    key = b"\xff" * 2048
    value = b"v" * 32
    root, nodes = _branch_chain(value)
    start = perf_counter()
    actual = trie.witness_get(root, key, nodes, secured=False)
    elapsed = perf_counter() - start
    assert actual == value
    assert elapsed < 0.5, f"witness_get took {elapsed:.3f} s (limit 0.500 s)"


def test_updates_4096_branch_levels_under_half_a_second() -> None:
    key = b"\xff" * 2048
    root, nodes = _branch_chain(b"v" * 32)
    replacement = b"w" * 32
    expected, _ = _branch_chain(replacement)
    _check_fast_update(root, [(key, replacement)], nodes, expected)


def test_inserts_8kib_key_at_empty_root_under_half_a_second(long_key: bytes) -> None:
    writes = [(long_key, long_key[-39:])]
    _check_fast_update(trie.root([]), writes, [], trie.root(writes))


def test_deletes_absent_8kib_key_at_empty_root_under_half_a_second(long_key: bytes) -> None:
    empty = trie.root([])
    _check_fast_update(empty, [(long_key, b"")], [], empty)


def _long_leaf(key: bytes) -> Trie:
    return Trie({key: key[:40], b"short": key[-48:]})


def test_changes_8kib_leaf_with_proof_under_half_a_second(long_key: bytes) -> None:
    before = _long_leaf(long_key)
    writes = [(long_key, long_key[5:10])]
    _check_fast_update(before.root, writes, before.proof(long_key), before.after(writes).root)


def test_deletes_8kib_leaf_with_collapse_sibling_under_half_a_second(long_key: bytes) -> None:
    before = _long_leaf(long_key)
    writes = [(long_key, b"")]
    after = before.after(writes)
    paths = before.proof_nodes([long_key])
    siblings = before.collapse_siblings(after) - paths
    assert siblings == {before.proof(b"short")[-1]}
    _check_fast_update(before.root, writes, sorted(paths | siblings), after.root)


def _long_extension(key: bytes) -> Trie:
    sibling = key[:-1] + b"\x0f"
    return Trie({key: key[-40:], sibling: key[:48]})


def test_changes_value_below_8kib_extension_with_proof_under_half_a_second(long_key: bytes) -> None:
    before = _long_extension(long_key)
    writes = [(long_key, long_key[-7:])]
    _check_fast_update(before.root, writes, before.proof(long_key), before.after(writes).root)


def test_pin_reads_8kib_key_from_only_its_proof(long_key: bytes) -> None:
    for before in (_long_leaf(long_key), _long_extension(long_key)):
        proof = before.proof(long_key)
        assert set(proof) < before.nodes()
        actual = trie.witness_get(before.root, long_key, proof, secured=False)
        assert actual == before.value(long_key)


def test_pin_last_nibble_split_preserves_the_unread_child_on_insert_and_delete() -> None:
    for left, right, outside in (
        (b"\xab", b"\xac", b"\xbb"),
        (b"\x12\x34\x21", b"\x12\x34\xe0", b"\x12\x35"),
    ):
        before = Trie({left: left * 40, right: right * 40})
        extension, child, _ = before.proof(left)
        assert as_bytes(as_list(rlp.decode(extension))[1]) == keccak256(child)
        proof = before.proof(outside)
        assert proof == [extension]
        for value in (b"new" + outside, b""):
            writes = [(outside, value)]
            expected = before.after(writes).root if value else before.root
            assert trie.witness_update(before.root, writes, proof) == expected
        with raises(TrieError, _missing(child)) as error:
            trie.witness_update(before.root, [(left, b"changed")], proof)
        assert error.value.code == 101


def test_pin_extension_splits_where_any_write_stops_or_diverges() -> None:
    for prefix in (b"", b"\xfe\x00"):
        left = prefix + b"\x12\x34\x50"
        right = prefix + b"\x12\x34\xa0"
        before = Trie({left: left * 20, right: right * 20})
        writes = [(prefix + b"\x12\x35", b"near"), (prefix, b"value"), (prefix + b"\x92", b"far")]
        proof = sorted(before.proof_nodes(key for key, _ in writes))
        assert proof == before.proof(left)[:1]
        expected = before.after(writes).root
        for order in (writes, writes[::-1]):
            assert trie.witness_update(before.root, order, proof) == expected


def test_pin_unchanged_write_preserves_the_original_node_encoding() -> None:
    for key in (b"\x97", b"\x06"):
        value = key * 40
        canonical = Trie({key: value}).root
        for node in _noncanonical_roots(key, value):
            original = keccak256(node)
            assert original != canonical
            assert trie.witness_update(original, [(key, value)], [node]) == original
