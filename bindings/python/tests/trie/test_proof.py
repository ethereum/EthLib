"""Proof verification against one `eth_getProof` response of ethereum/execution-apis."""

# The response proves one account in the state of block 60 of the test chain, and one of its slots.
# `rpc/fixtures/README.md` gives the origin of the file and its licence.

import json
from pathlib import Path

import pytest

from ethlib.cryptography.keccak import keccak256
from ethlib.errors import TrieError
from ethlib.execution import trie
from ethlib.serialization import rlp
from raising import raises
from trie_reference import Trie

_FILE = (
    Path(__file__).resolve().parents[1]
    / "rpc"
    / "fixtures"
    / "eth_getProof"
    / "get-account-proof-with-storage.io"
)

# The response is the line after `<< `.
_RESPONSE = next(
    json.loads(line[3:])["result"]
    for line in _FILE.read_text().splitlines()
    if line.startswith("<< ")
)

# The state root that the account proof starts from: the hash of its first node.
# The file holds no state root, so this test states it, as block 60 of `tests/chain.rlp` gives it.
STATE_ROOT = bytes.fromhex("a6bd32516beae9780a8c90563bb28c18f4299855f3f9d7c1de2db9a609ce63ec")


def _hex(text: str) -> bytes:
    return bytes.fromhex(text[2:])


def _scalar(text: str) -> bytes:
    # A scalar is its big-endian bytes with no leading zero, so zero is the empty string.
    value = int(text, 16)
    return value.to_bytes((value.bit_length() + 7) // 8, "big")


def test_account_proof() -> None:
    # The value of an account is the RLP list of its nonce, balance, storage root and code hash.
    account = rlp.encode(
        [
            _scalar(_RESPONSE["nonce"]),
            _scalar(_RESPONSE["balance"]),
            _hex(_RESPONSE["storageHash"]),
            _hex(_RESPONSE["codeHash"]),
        ]
    )
    address = _hex(_RESPONSE["address"])
    proof = [_hex(node) for node in _RESPONSE["accountProof"]]
    assert trie.verify_proof(STATE_ROOT, address, proof, secured=True) == account
    assert trie.verify_proof(STATE_ROOT, address, tuple(proof), secured=True) == account


def test_storage_proof() -> None:
    # The key of a slot is the slot on 32 bytes, and its value is the RLP encoding of the word.
    slot = _RESPONSE["storageProof"][0]
    key = int(slot["key"], 16).to_bytes(32, "big")
    proof = [_hex(node) for node in slot["proof"]]
    expected = rlp.encode(_scalar(slot["value"]))
    assert trie.verify_proof(_hex(_RESPONSE["storageHash"]), key, proof, secured=True) == expected


def test_rejects_tampered_node() -> None:
    # A changed byte in the root node no longer hashes to the state root.
    proof = [_hex(node) for node in _RESPONSE["accountProof"]]
    proof[0] = proof[0][:-1] + bytes([proof[0][-1] ^ 1])
    # The root points to the node by the state root, and the node hashes to something else.
    message = (
        "proof does not verify: EthLib.Execution.Trie.ProofError.hashMismatch "
        f"(expected := 0x{STATE_ROOT.hex()}) (actual := 0x{keccak256(proof[0]).hex()})"
    )
    with raises(ValueError, message):
        trie.verify_proof(STATE_ROOT, _hex(_RESPONSE["address"]), proof, secured=True)


def test_rejects_short_root() -> None:
    proof = [_hex(node) for node in _RESPONSE["accountProof"]]
    with raises(ValueError, "bad root size: 31, expected 32"):
        trie.verify_proof(STATE_ROOT[:31], _hex(_RESPONSE["address"]), proof, secured=True)


# Proofs of the key 0x01, built by hand, with one node each.
# The trie does not hash its keys.
# The root is the hash of the node, so each proof passes the hash check.
# Each proof then fails on the shape of its node.
_KEY = bytes([1])

_NODE_ERRORS = [
    pytest.param(
        # A leaf whose path starts with the nibble 4.
        # No flag and parity give the nibble 4.
        "4fa752b07e557b1947c490ba35fd16c769a0d3438f6dec179798210a7b74f6e7",
        "c24001",
        104,
        "EthLib.Execution.Trie.ProofError.hexPrefix "
        "(EthLib.Execution.Trie.HexPrefixError.invalidFirstNibble (nibble := 4))",
        id="hex_prefix",
    ),
    pytest.param(
        # A list of three items.
        # It is neither a leaf, an extension nor a branch.
        "8d3fc38cad3086ab848b1d779e0a7c77b164869d4546e1b6b9a4feb717dd8686",
        "c3010203",
        105,
        "EthLib.Execution.Trie.ProofError.invalidNode",
        id="invalid_node",
    ),
    pytest.param(
        # A branch whose child at the nibble 0 is a string of 5 bytes, and at the nibble 1 is 0x01.
        # The key goes through the nibble 0.
        "dcc3a5c9415f2c05626a902bbdbc47f76075032612fc193a9bc2c3edd13396de",
        "d685070707070701808080808080808080808080808080",
        106,
        "EthLib.Execution.Trie.ProofError.invalidReference (size := 5)",
        id="invalid_reference",
    ),
    pytest.param(
        # An extension whose path is empty.
        # Its child is a 32-byte reference: the byte 0x09, 32 times.
        "9241117e4ec9e0713a2e7db7d44fbb7347f42337308ee0fee823168c181cad79",
        "e200a0" + "09" * 32,
        107,
        "EthLib.Execution.Trie.ProofError.emptyExtension",
        id="empty_extension",
    ),
]


@pytest.mark.parametrize(("root", "node", "code", "name"), _NODE_ERRORS)
def test_rejects_malformed_node(root: str, node: str, code: int, name: str) -> None:
    """A node of a shape that no trie builds is rejected, with the code of its kind."""
    with raises(TrieError, f"proof does not verify: {name}") as error:
        trie.verify_proof(bytes.fromhex(root), _KEY, [bytes.fromhex(node)], secured=False)
    assert error.value.code == code


# A leaf at the path 0x01 with the value 0x05.
# It is the list of the path 0x2001 and the string 0x05.
_LEAF_ROOT = bytes.fromhex("5aa296fd5f7f7632ea2aa4071c09ffc08a6135c58510573f83c1e0c49dc276c4")
_LEAF = bytes.fromhex("c482200105")


def test_leaf_proof() -> None:
    """A proof of one leaf gives the value of the leaf."""
    assert trie.verify_proof(_LEAF_ROOT, _KEY, [_LEAF], secured=False) == bytes([5])


# A branch with the empty value () of Appendix D of the Yellow Paper sets no key, nor does a leaf.
# The export gives no bytes for both, so these vectors pin the export, not the Lean value.
_EMPTY_VALUE_NODES = [
    # A leaf at the path 0x12 with the empty value: the list of the path 0x2012 and of b"".
    pytest.param(bytes.fromhex("c482201280"), b"\x12", id="leaf"),
    # A branch whose children 0 and 1 are leaves of the values a and b, with the empty value.
    # The empty key ends at the branch.
    pytest.param(bytes.fromhex("d5c22061c22062" + "80" * 15), b"", id="branch"),
]


@pytest.mark.parametrize(("node", "key"), _EMPTY_VALUE_NODES)
def test_empty_value_sets_no_key(node: bytes, key: bytes) -> None:
    """A leaf or a branch with an empty value at the end of the path shows the key not set."""
    assert trie.verify_proof(keccak256(node), key, [node], secured=False) is None


# Nodes that the composition c and the node cap n of Appendix D of the Yellow Paper never build.
# Each vector is built by hand and breaks one rule, on the path of the key 0x12.
# The root of each proof is the Keccak-256 hash of its first node.
# A 32-byte reference inside a node is the Keccak-256 hash of the next node.
_NONCANONICAL = [
    pytest.param(
        # A branch that holds inside it, at the nibble 1, a leaf of 43 bytes.
        # n holds a node of 32 bytes or more by its hash.
        ["f83d80ea32a8" + "78" * 40 + "80c23479" + "80" * 13],
        109,
        "inlineNode (size := 43)",
        id="inline_43",
    ),
    pytest.param(
        # A branch that holds inside it, at the nibble 1, a leaf of exactly 32 bytes.
        # n holds a node inside its parent only below 32 bytes.
        ["f280df329d" + "78" * 29 + "80c23479" + "80" * 13],
        109,
        "inlineNode (size := 32)",
        id="inline_32",
    ),
    pytest.param(
        # A branch that holds by its hash, at the nibble 1, the leaf 0xc23278 of 3 bytes.
        # n holds a node of fewer than 32 bytes inside its parent.
        [
            "f380a0965b1448d519bcaa3fc517610e79890cc24096d97ada6ee283754bf9059896"
            "1680c23479" + "80" * 13,
            "c23278",
        ],
        110,
        "hashedNode (size := 3)",
        id="hashed_3",
    ),
    pytest.param(
        # A branch whose only set slot is a leaf at the nibble 1.
        # c builds a branch only where two keys part or one ends, so it would build a leaf here.
        ["d380c23278808080808080808080808080808080"],
        111,
        "sparseBranch",
        id="sparse_branch",
    ),
    pytest.param(
        # The same branch with the byte 0x01 at the nibble 3, off the path.
        # n gives a child as the empty string or a 32-byte hash, so 0x01 sets no slot.
        ["d380c2327880" + "01" + "80" * 13],
        106,
        "invalidReference (size := 1)",
        id="sparse_branch_junk_reference",
    ),
    pytest.param(
        # An extension of the nibble 1 that holds inside it a leaf.
        # c builds an extension only over a run that two keys share, so its child is a branch.
        ["c411c23276"],
        112,
        "extensionChild",
        id="extension_inline_leaf",
    ),
    pytest.param(
        # An extension of the nibble 1 that holds by its hash a leaf of 43 bytes.
        [
            "e211a0df29d413db0a185cf87ee6df4303a5722651e57e1fbff000725901ff1265c853",
            "ea32a8" + "76" * 40,
        ],
        112,
        "extensionChild",
        id="extension_hashed_leaf",
    ),
]


@pytest.mark.parametrize(("nodes", "code", "name"), _NONCANONICAL)
def test_rejects_noncanonical_node(nodes: list[str], code: int, name: str) -> None:
    """A node on the path that Appendix D never builds is rejected, with the code of its rule."""
    proof = [bytes.fromhex(node) for node in nodes]
    with raises(
        TrieError, f"proof does not verify: EthLib.Execution.Trie.ProofError.{name}"
    ) as error:
        trie.verify_proof(keccak256(proof[0]), b"\x12", proof, secured=False)
    assert error.value.code == code


def test_rejects_unused_node() -> None:
    """A proof that holds a node beyond those of the path is rejected, even if the path holds."""
    with raises(
        TrieError,
        "proof does not verify: EthLib.Execution.Trie.ProofError.unusedNodes (count := 1)",
    ) as error:
        trie.verify_proof(_LEAF_ROOT, _KEY, [_LEAF, _LEAF], secured=False)
    assert error.value.code == 108


# The root of the empty trie: keccak256(0x80), the hash of the encoding of b"".
_EMPTY_ROOT = bytes.fromhex("56e81f171bcc55a6ff8345e692c0f86e5b48e01b996cadc001622fb5e363b421")


def test_empty_root() -> None:
    """The root of the empty trie is the hash of 0x80, and the trie gives it."""
    assert _EMPTY_ROOT == keccak256(rlp.encode(b"")) == trie.root([]) == trie.root([], secured=True)


@pytest.mark.parametrize("proof", [[], [b"\x80"]], ids=["no_node", "encoding"])
@pytest.mark.parametrize("key", [b"", _KEY, bytes(32), b"\xff" * 32], ids=["0", "1", "32", "ff"])
@pytest.mark.parametrize("secured", [False, True])
def test_empty_trie(proof: list[bytes], key: bytes, secured: bool) -> None:
    """The empty trie has no node, so no node and its encoding 0x80 both show any key not set."""
    assert trie.verify_proof(_EMPTY_ROOT, key, proof, secured=secured) is None


def test_no_node_other_root() -> None:
    """A proof of no nodes against another root lacks the root node."""
    with raises(
        TrieError,
        "proof does not verify: EthLib.Execution.Trie.ProofError.missingNode "
        f"(hash := some 0x{_LEAF_ROOT.hex()})",
    ) as error:
        trie.verify_proof(_LEAF_ROOT, _KEY, [], secured=False)
    assert error.value.code == 101


def test_empty_trie_extra_node() -> None:
    """A node after the encoding of the empty trie is not read, so the proof is rejected."""
    with raises(
        TrieError,
        "proof does not verify: EthLib.Execution.Trie.ProofError.unusedNodes (count := 1)",
    ):
        trie.verify_proof(_EMPTY_ROOT, _KEY, [b"\x80", _LEAF], secured=False)


# Two keys that part at their 61st nibble, each with a value of 27 bytes.
# Each leaf is the list of its 2-byte path and its value, so it encodes in exactly 32 bytes.
# Appendix D of the Yellow Paper holds a node of 32 bytes or more by its hash, so each leaf is.
_HASHED_KEYS = [bytes(30) + bytes([0x00, 0x01]), bytes(30) + bytes([0x10, 0x01])]
_HASHED_PAIRS = {_HASHED_KEYS[0]: b"\x01" * 27, _HASHED_KEYS[1]: b"\x02" * 27}
_HASHED_TRIE = Trie(_HASHED_PAIRS)
# The root of the two pairs, as the reference trie builds it.
_HASHED_ROOT = bytes.fromhex("506427388a4ce0b5e47e6c1d96373b2e17115477706556b3a3426c2dc6c42e2c")


def test_root_of_a_leaf_of_32_bytes() -> None:
    """The root holds each leaf of 32 bytes by its hash, as the reference trie does."""
    assert _HASHED_TRIE.root == _HASHED_ROOT == trie.root(list(_HASHED_PAIRS.items()))


def test_proof_of_a_leaf_of_32_bytes() -> None:
    """A proof lists the leaf of 32 bytes as a node of its own, below the extension and branch."""
    proof = _HASHED_TRIE.proof(_HASHED_KEYS[1])
    assert [len(node) for node in proof] == [67, 83, 32]
    assert trie.verify_proof(_HASHED_ROOT, _HASHED_KEYS[1], proof) == b"\x02" * 27


def test_proof_without_the_leaf_of_32_bytes() -> None:
    """The branch holds the leaf by its hash, so a proof without the leaf lacks a node."""
    proof = _HASHED_TRIE.proof(_HASHED_KEYS[1])
    with raises(
        TrieError,
        "proof does not verify: EthLib.Execution.Trie.ProofError.missingNode "
        f"(hash := some 0x{keccak256(proof[2]).hex()})",
    ):
        trie.verify_proof(_HASHED_ROOT, _HASHED_KEYS[1], proof[:2])
