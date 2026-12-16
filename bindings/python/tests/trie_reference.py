"""A reference Merkle Patricia trie over byte strings, with its root and the proof of each key."""

# It is written apart from EthLib's trie and follows Appendix D of the Yellow Paper.
# It shares only Keccak-256 and RLP with EthLib, which have their own vector suites.
# The caller supplies each key as its path, after any key hashing.

from collections.abc import Iterable
from typing import TypeAlias

from ethlib.cryptography import keccak
from ethlib.serialization import rlp
from rlp_items import as_bytes, as_list

# A node as its parent holds it: the RLP structure of a short node, or the hash of a long one.
Node: TypeAlias = rlp.Item


def nibbles(key: bytes) -> list[int]:
    """The path of a key: its nibbles, high nibble first."""
    return [n for byte in key for n in (byte >> 4, byte & 0xF)]


def _compact(path: list[int], leaf: bool) -> bytes:
    """The hex-prefix encoding of a path, HP of Appendix C."""
    flag = 2 * leaf + len(path) % 2
    padded = [flag] + ([] if len(path) % 2 else [0]) + path
    return bytes(16 * high + low for high, low in zip(padded[::2], padded[1::2], strict=True))


def _shared(paths: list[list[int]], level: int) -> int:
    """The number of nibbles after `level` that every path shares."""
    length = len(paths[0]) - level
    for path in paths[1:]:
        n = 0
        length = min(length, len(path) - level)
        while n < length and path[level + n] == paths[0][level + n]:
            n += 1
        length = n
    return length


class Trie:
    """A trie of byte strings, with the encoding of every node that its parent holds by hash."""

    def __init__(self, pairs: dict[bytes, bytes]) -> None:
        self._pairs = {key: value for key, value in pairs.items() if value}
        self._paths = {key: nibbles(key) for key in self._pairs}
        self._nodes: dict[bytes, bytes] = {}
        self._branch_children: dict[tuple[int, ...], list[Node]] = {}
        # The root is the hash of the root node's encoding, even when it is short.
        encoded = rlp.encode(self._build(sorted(self._pairs), 0))
        self.root = keccak.keccak256(encoded)
        self._nodes[self.root] = encoded

    def _held(self, node: Node) -> Node:
        encoded = rlp.encode(node)
        if len(encoded) < 32:
            return node
        digest = keccak.keccak256(encoded)
        self._nodes[digest] = encoded
        return digest

    def _build(self, keys: list[bytes], level: int) -> Node:
        if not keys:
            return b""
        paths = [self._paths[key] for key in keys]
        if len(keys) == 1:
            return [_compact(paths[0][level:], True), self._pairs[keys[0]]]
        shared = _shared(paths, level)
        if shared:
            child = self._held(self._build(keys, level + shared))
            return [_compact(paths[0][level : level + shared], False), child]
        groups: list[list[bytes]] = [[] for _ in range(16)]
        value = b""
        for key, path in zip(keys, paths, strict=True):
            if len(path) == level:
                value = self._pairs[key]
            else:
                groups[path[level]].append(key)
        children = [self._held(self._build(group, level + 1)) for group in groups]
        self._branch_children[tuple(paths[0][:level])] = children
        return [*children, value]

    def after(self, writes: Iterable[tuple[bytes, bytes]]) -> "Trie":
        """Build the full post-state trie from the source map and the final value of each key."""
        return Trie(self._pairs | dict(writes))

    def value(self, key: bytes) -> bytes | None:
        """The value at the key in the source map."""
        return self._pairs.get(key)

    def nodes(self) -> set[bytes]:
        """The encoded root and hashed descendants, or no nodes for the empty trie."""
        return set(self._nodes.values()) if self._pairs else set()

    def proof_nodes(self, keys: Iterable[bytes]) -> set[bytes]:
        """The union of the paths of the keys, excluding the synthetic empty root."""
        return {node for key in keys for node in self.proof(key)} if self._pairs else set()

    def collapse_siblings(self, after: "Trie") -> set[bytes]:
        """The hashed children of branches that disappear at their original nibble paths."""
        return {
            self._nodes[child]
            for path in self._branch_children.keys() - after._branch_children.keys()
            for child in self._branch_children[path]
            if isinstance(child, bytes) and len(child) == 32
        }

    def proof(self, key: bytes) -> list[bytes]:
        """The encodings of the root node and of each node on the path of `key` held by hash."""
        path = nibbles(key)
        out: list[bytes] = []
        node: Node = self.root
        while True:
            if isinstance(node, bytes):
                if not node:
                    return out
                out.append(self._nodes[node])
                node = rlp.decode(self._nodes[node])
                # The root of the empty trie is the encoding of the empty string.
                if not node:
                    return out
            items = as_list(node)
            if len(items) == 17:
                if not path:
                    return out
                node, path = items[path[0]], path[1:]
                continue
            # A leaf or an extension: its path follows the flag nibble and its padding.
            compact = nibbles(as_bytes(items[0]))
            segment = compact[2 - compact[0] % 2 :]
            if compact[0] >= 2 or path[: len(segment)] != segment:
                return out
            node, path = items[1], path[len(segment) :]
