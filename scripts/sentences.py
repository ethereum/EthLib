"""The rule that each sentence of a Python docstring or comment fits on one line."""

import re
from collections.abc import Sequence
from typing import Final

# A line that starts a list item.
_LIST_ITEM: Final = re.compile(r"(?:[-*+]|\d+[.)])(?:\s|$)")
# A line of a provenance record, such as `Commit: <hash>`, which is a field and not a sentence.
_RECORD: Final = re.compile(
    r"(?:Files?|File sha256|Directory|Repository|Commit|Release|Section|Source|Licen[cs]e"
    r"|SPDX-License-Identifier):\s"
)
# A line that opens or closes a fenced block.
_FENCE: Final = re.compile(r"(```|~~~)")
# A URL alone, or a Markdown link reference definition `[label]: URL`.
_URL: Final = re.compile(r"(?:\[[^\]\n]+\]:\s*)?<?https?://\S+?>?")
# The end of a sentence: a full stop, a question mark, an exclamation mark or a colon.
# Closing brackets, quotes or emphasis may follow it.
_SENTENCE_END: Final = re.compile(r"[.?!:][)\]\"'`*_]*$")
# The starts of a line that is not a sentence: a heading, a table row, a shebang and a doctest.
_NOT_PROSE: Final = ("#", "|", "!", ">>>")


def _indentation(line: str) -> int:
    """Return the number of spaces at the start of a line."""
    return len(line) - len(line.lstrip(" "))


def wrapped_lines(lines: Sequence[tuple[int, str]]) -> list[int]:
    """
    Return the number of each line that continues a sentence of the line above.

    The lines are pairs of a line number and a text, with their common indentation kept.
    The line above is prose that does not end a sentence.
    Prose is a line with a letter or a digit that is no heading, table row, doctest or URL alone.
    A field of a provenance record is not prose either.

    A blank line, a fenced or indented code block, and a line that is not prose end a paragraph.
    A new list item continues nothing.
    A line that ends with a colon is open only to a next line that starts with a lowercase letter.
    Indented code is indented by four spaces more than the least indented line.
    """
    base = min((_indentation(text) for _, text in lines if text.strip()), default=0)
    found = []
    in_fence = False
    # The previous prose line of the paragraph, when it does not end a sentence.
    open_line = False
    # The previous prose line of the paragraph, when it ends with a colon.
    after_colon = False
    for number, text in lines:
        stripped = text.strip()
        if _FENCE.match(stripped):
            in_fence = not in_fence
            open_line = after_colon = False
            continue
        code = in_fence or _indentation(text) >= base + 4
        prose = (
            bool(stripped)
            and not code
            and not stripped.startswith(_NOT_PROSE)
            and not _URL.fullmatch(stripped)
            and not _RECORD.match(stripped)
            and any(character.isalnum() for character in stripped)
        )
        if not prose:
            open_line = after_colon = False
            continue
        # After a colon, a new sentence starts with a capital, and a run-on sentence does not.
        run_on = after_colon and stripped[0].islower()
        if (open_line or run_on) and not _LIST_ITEM.match(stripped):
            found.append(number)
        open_line = not _SENTENCE_END.search(stripped)
        after_colon = stripped.endswith(":")
    return found
