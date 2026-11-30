"""Read a decoded RLP item in the shape that a test expects, or raise TypeError."""

from ethlib.serialization.rlp import Item


def _at(item: Item, path: tuple[int, ...]) -> Item:
    """The item at the path of indices, each step into a list."""
    for index in path:
        item = as_list(item)[index]
    return item


def as_list(item: Item, *path: int) -> list[Item]:
    """The list at the path inside the item, not a copy; a byte string raises TypeError."""
    found = _at(item, path)
    if not isinstance(found, list):
        raise TypeError(f"expected an RLP list, got the byte string {found!r}")
    return found


def as_bytes(item: Item, *path: int) -> bytes:
    """The byte string at the path inside the item; a list raises TypeError."""
    found = _at(item, path)
    if not isinstance(found, bytes):
        raise TypeError(f"expected an RLP byte string, got the list {found!r}")
    return found


def as_int(item: Item, *path: int) -> int:
    """The big-endian integer of the byte string at the path inside the item."""
    return int.from_bytes(as_bytes(item, *path), "big")
