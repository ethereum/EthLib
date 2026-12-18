"""List the C readers of Lean exports for `lake exe gen-bindings --check`."""

import json
import re

from soundness_facts import ROOT, c_without_declarations

# The generic callers: the second also passes the proof check of the PQ exports.
CALLERS = {"call_pyvalue_export", "call_pyvalue_export_pq"}


def _end(tokens: list[str], start: int) -> int:
    """The position just after the parenthesis that closes the one at `start`."""
    depth = 0
    for pos in range(start, len(tokens)):
        depth += {"(": 1, ")": -1}.get(tokens[pos], 0)
        if depth == 0:
            return pos + 1
    raise ValueError(f"unclosed call of {tokens[start - 1]}")


def _reader(tokens: list[str], start: int, end: int) -> str:
    """The function that takes this value as its first argument, or "" for another use."""
    if tokens[start - 1] == "(" and tokens[end] in {",", ")"}:
        reader = tokens[start - 2]
        # The generic callers take an export itself, never a result.
        if reader not in CALLERS:
            return reader
    return ""


def _uses(tokens: list[str], pos: int) -> list[str]:
    """Each reader of an export, including an empty name for a use the check cannot follow."""
    if tokens[pos - 2] in CALLERS and tokens[pos - 1] == "(" and tokens[pos + 1] == ",":
        return [tokens[pos - 2]]
    if tokens[pos + 1] != "(":
        return [""]
    end = _end(tokens, pos + 1)
    if tokens[pos - 1] != "=" or tokens[end] != ";":
        return [_reader(tokens, pos, end)]

    # Some wrappers keep the result in a local to free input buffers first or to read it twice.
    # A variable declared earlier can have readers outside the block of the assignment.
    if tokens[pos - 4 : pos - 2] != ["lean_object", "*"]:
        return [""]
    # Check every use of that local, including any in a nested block.
    local = tokens[pos - 2]
    uses = []
    depth = 0
    for use in range(end + 1, len(tokens)):
        depth += {"{": 1, "}": -1}.get(tokens[use], 0)
        if depth < 0:
            break
        if tokens[use] == local:
            uses.append(_reader(tokens, use, use + 1))
    return uses or [""]


def readers(source: str) -> list[tuple[str, str]]:
    """The export and the reader at every use, including repeats and unrecognised uses."""
    # Empty sentinels keep the look back and the look ahead of a name at an edge inside the list.
    tokens = ["", "", *re.findall(r"\w+|\S", c_without_declarations(source)), ""]
    return [
        (word, reader)
        for pos, word in enumerate(tokens)
        if word.startswith("eth_")
        for reader in _uses(tokens, pos)
    ]


if __name__ == "__main__":
    files = sorted((ROOT / "bindings" / "python").glob("*.c"))
    print(json.dumps([pair for path in files for pair in readers(path.read_text())]))
