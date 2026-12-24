"""The range check of a trie, against ranges and proofs that a reference trie builds."""

# Each key is the Keccak-256 hash of one byte, so the paths spread over the whole trie.
# The reference trie in `trie_reference.py` builds the root and the proofs apart from EthLib.

from collections.abc import Mapping

import pytest

from ethlib.cryptography import keccak
from ethlib.errors import TrieError
from ethlib.execution import trie
from ethlib.serialization import rlp
from raising import raises
from trie_reference import Trie

KEYS = sorted(keccak.keccak256(bytes([n])) for n in range(200))
PAIRS = {key: b"\x01" + key[:3] for key in KEYS}
TRIE = Trie(PAIRS)
ZERO = bytes(32)
TOP = b"\xff" * 32


def _range(first: int, end: int) -> list[tuple[bytes, bytes]]:
    """The entries of the keys from index `first` up to `end`, excluded."""
    return [(key, PAIRS[key]) for key in KEYS[first:end]]


def _proof(start: bytes, entries: list[tuple[bytes, bytes]]) -> list[bytes]:
    """The boundary proofs of a range: the path of its start and the path of its last key."""
    return TRIE.proof(start) + (TRIE.proof(entries[-1][0]) if entries else [])


def _check(start: bytes, entries: list[tuple[bytes, bytes]]) -> bool:
    return trie.verify_range(TRIE.root, start, entries, _proof(start, entries))


def _fault(name: str) -> str:
    """The message of a range that fails with the error `name`."""
    return f"range does not verify: EthLib.Execution.Trie.RangeError.{name}"


def test_reference_root() -> None:
    # The reference trie and EthLib agree on the root of the keys.
    assert TRIE.root == trie.root(list(PAIRS.items()))


def test_whole_trie_without_proof() -> None:
    assert trie.verify_range(TRIE.root, ZERO, _range(0, 200), []) is False


@pytest.mark.parametrize(
    ("first", "end", "more"),
    [(0, 50, True), (0, 200, False), (37, 120, True), (150, 200, False), (0, 1, True)],
)
def test_ranges_from_a_key(first: int, end: int, more: bool) -> None:
    start = ZERO if first == 0 else KEYS[first]
    assert _check(start, _range(first, end)) is more


def test_start_between_two_keys() -> None:
    # A start that the trie does not hold, just above the key before the range.
    start = (int.from_bytes(KEYS[36], "big") + 1).to_bytes(32, "big")
    assert _check(start, _range(37, 120)) is True


def test_last_key_alone() -> None:
    assert _check(KEYS[199], _range(199, 200)) is False


def test_nothing_after_the_start() -> None:
    assert _check(TOP, []) is False


def test_empty_trie_proved_by_its_encoding() -> None:
    # The empty trie is the one node 0x80, the encoding of b"", and its root is the hash of 0x80.
    empty = Trie({})
    assert empty.proof(ZERO) == [b"\x80"]
    # snap.md: a reply must prove the start even if it is absent, so 0x80 proves an empty range.
    # False accepts the range with no key after it; a rejection raises.
    assert trie.verify_range(empty.root, ZERO, [], [b"\x80"]) is False


def test_rejects_an_empty_range_before_keys() -> None:
    # Keys remain after the start, so an empty range hides them.
    with raises(TrieError, _fault("mismatch")):
        _check(KEYS[150], [])


def test_rejects_a_gap() -> None:
    entries = _range(37, 120)
    del entries[40]
    with raises(TrieError, _fault("mismatch")) as error:
        trie.verify_range(TRIE.root, KEYS[37], entries, _proof(KEYS[37], _range(37, 120)))
    assert error.value.code == 207


def test_rejects_a_skipped_first_key() -> None:
    # The range starts one key late, so the key at the start is missing.
    entries = _range(38, 120)
    with raises(TrieError, _fault("mismatch")):
        trie.verify_range(TRIE.root, KEYS[37], entries, _proof(KEYS[37], entries))


def test_rejects_an_invented_key() -> None:
    entries = _range(37, 120)
    invented = (int.from_bytes(KEYS[60], "big") + 1).to_bytes(32, "big")
    entries.insert(24, (invented, b"\x01"))
    with raises(TrieError, _fault("mismatch")):
        trie.verify_range(TRIE.root, KEYS[37], entries, _proof(KEYS[37], entries))


def test_rejects_a_changed_value() -> None:
    entries = _range(37, 120)
    entries[10] = (entries[10][0], b"\x02")
    with raises(TrieError, _fault("mismatch")):
        _check(KEYS[37], entries)


def test_rejects_a_partial_range_without_proof() -> None:
    with raises(TrieError, _fault("mismatch")):
        trie.verify_range(TRIE.root, ZERO, _range(0, 199), [])


def test_rejects_reordered_keys() -> None:
    entries = _range(37, 120)
    entries[3], entries[4] = entries[4], entries[3]
    # The key at index 4 is now below the key before it.
    with raises(TrieError, _fault("unsorted (index := 4)")) as error:
        _check(KEYS[37], entries)
    assert error.value.code == 201


def test_rejects_a_key_below_the_start() -> None:
    # The first entry, key 37, is below the start, key 38.
    with raises(TrieError, _fault("beforeStart (index := 0)")) as error:
        _check(KEYS[38], _range(37, 120))
    assert error.value.code == 202


def test_rejects_an_empty_value() -> None:
    entries = _range(37, 120)
    entries[5] = (entries[5][0], b"")
    with raises(TrieError, _fault("emptyValue (index := 5)")) as error:
        _check(KEYS[37], entries)
    assert error.value.code == 203


def test_rejects_a_missing_proof_node() -> None:
    # Only the root node: the walk down the two paths lacks the next node.
    entries = _range(37, 120)
    with raises(
        TrieError,
        "range does not verify: EthLib.Execution.Trie.RangeError.proof "
        "(EthLib.Execution.Trie.ProofError.missingNode "
        f"(hash := some 0x{keccak.keccak256(TRIE.proof(KEYS[37])[1]).hex()}))",
    ) as error:
        trie.verify_range(TRIE.root, KEYS[37], entries, TRIE.proof(KEYS[37])[:1])
    assert error.value.code == 204


def test_ignores_repeated_proof_nodes() -> None:
    # The two boundary proofs share their upper nodes, so a sender may list them twice.
    entries = _range(37, 120)
    proof = _proof(KEYS[37], entries)
    assert trie.verify_range(TRIE.root, KEYS[37], entries, proof + proof) is True


def test_rejects_a_short_root() -> None:
    with raises(TrieError, "expected 32 bytes, got 31"):
        trie.verify_range(TRIE.root[:31], ZERO, _range(0, 200), [])


# Sixteen keys that share 30 bytes, and one far key.
# Their leaves encode in under 32 bytes, so each sits inside its parent and no proof lists it.
CLOSE = sorted([bytes(30) + bytes([n, 1]) for n in range(16)] + [TOP])
CLOSE_PAIRS = {key: b"\x01" for key in CLOSE}
CLOSE_TRIE = Trie(CLOSE_PAIRS)


def test_reference_root_of_inline_nodes() -> None:
    assert CLOSE_TRIE.root == trie.root(list(CLOSE_PAIRS.items()))


def test_range_over_inline_nodes() -> None:
    entries = [(key, b"\x01") for key in CLOSE[3:12]]
    proof = CLOSE_TRIE.proof(CLOSE[3]) + CLOSE_TRIE.proof(CLOSE[11])
    assert trie.verify_range(CLOSE_TRIE.root, CLOSE[3], entries, proof) is True


def test_rejects_a_changed_inline_value() -> None:
    entries = [(key, b"\x01") for key in CLOSE[3:12]]
    proof = CLOSE_TRIE.proof(CLOSE[3]) + CLOSE_TRIE.proof(CLOSE[11])
    entries[4] = (entries[4][0], b"\x02")
    with raises(TrieError, _fault("mismatch")):
        trie.verify_range(CLOSE_TRIE.root, CLOSE[3], entries, proof)


# Proofs built by hand from c and n of Appendix D of the Yellow Paper.
# The first four break one rule of the nodes each.
# A 32-byte reference is the Keccak-256 hash of the RLP of the node that it names.
ONES = b"\x11" * 32
# The leaf of ONES below the nibble 1: HP of its last 63 nibbles, then its value, in 35 bytes.
ONES_LEAF: list[rlp.Item] = [b"\x31" + b"\x11" * 31, b"\x01"]
ONES_LEAF_RLP = rlp.encode(ONES_LEAF)


def _branch(children: Mapping[int, rlp.Item]) -> list[rlp.Item]:
    """A branch with the given children and the empty value."""
    return [children.get(nibble, b"") for nibble in range(16)] + [b""]


def _proof_fault(fault: str) -> str:
    """The message of a range whose proof fails with the error `fault`."""
    return _fault(f"proof (EthLib.Execution.Trie.ProofError.{fault})")


def _check_root(nodes: list[bytes], entries: list[tuple[bytes, bytes]]) -> bool:
    """Check a range from zero, with the first node as the root."""
    return trie.verify_range(keccak.keccak256(nodes[0]), ZERO, entries, nodes)


def test_rejects_an_inline_node_of_32_bytes_or_more() -> None:
    # The root holds the leaf of 35 bytes inside it, where n holds it by its hash.
    # A second child keeps the root from being a sparse branch.
    nodes = [rlp.encode(_branch({1: ONES_LEAF, 2: keccak.keccak256(b"")}))]
    with raises(TrieError, _proof_fault("inlineNode (size := 35)")) as error:
        _check_root(nodes, [(ONES, b"\x01")])
    assert error.value.code == 204


def test_rejects_a_hashed_node_under_32_bytes() -> None:
    # Two keys share 63 nibbles; the branch below their run encodes in 22 bytes.
    keys = [bytes(31) + b"\x01", bytes(31) + b"\x02"]
    entries = [(key, b"\x01") for key in keys]
    branch = rlp.encode(_branch({1: [b"\x20", b"\x01"], 2: [b"\x20", b"\x01"]}))
    # The honest extension holds the branch inside it.
    honest = [rlp.encode([b"\x10" + bytes(31), rlp.decode(branch)])]
    assert _check_root(honest, entries) is False
    # n holds a node by its hash only from 32 bytes on.
    nodes = [rlp.encode([b"\x10" + bytes(31), keccak.keccak256(branch)]), branch]
    with raises(TrieError, _proof_fault("hashedNode (size := 22)")):
        _check_root(nodes, entries)


def test_rejects_a_sparse_branch() -> None:
    # The root sets one child and no value, where c builds a leaf.
    nodes = [rlp.encode(_branch({1: keccak.keccak256(ONES_LEAF_RLP)})), ONES_LEAF_RLP]
    with raises(TrieError, _proof_fault("sparseBranch")):
        _check_root(nodes, [(ONES, b"\x01")])


def test_rejects_an_extension_over_a_leaf() -> None:
    # The root is an extension of the nibble 1 whose child is the leaf, where c builds a branch.
    nodes = [rlp.encode([b"\x11", keccak.keccak256(ONES_LEAF_RLP)]), ONES_LEAF_RLP]
    with raises(TrieError, _proof_fault("extensionChild")):
        _check_root(nodes, [(ONES, b"\x01")])


# Entries off an extension, and a leaf whose empty value sets no key.
def test_rejects_entries_off_the_run_of_an_extension() -> None:
    # The root is an extension of the nibble 5, but the last entry starts with the nibble 6.
    keys = [b"\x5a" + ONES[1:], b"\x6a" + ONES[1:]]
    nodes = [rlp.encode([b"\x15", keccak.keccak256(b"")])]
    with raises(TrieError, _fault("mismatch")):
        _check_root(nodes, [(key, b"\x01") for key in keys])


def test_leaf_with_empty_value_sets_no_key() -> None:
    # The root is a leaf of ONES with the empty value, which sets no key, as in a proof of one key.
    nodes = [rlp.encode([b"\x20" + ONES, b""])]
    assert _check_root(nodes, []) is False
