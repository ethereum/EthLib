"""Check the line length and the comment layout of Lean files, or of the lines a branch changes."""

import argparse
import re
import sys
from collections.abc import Callable
from dataclasses import dataclass
from itertools import pairwise
from pathlib import Path
from typing import Literal

from git_files import GitError, added_lines, git, untracked_lines

ROOT = Path(__file__).resolve().parent.parent

# The Mathlib limit on the length of a line.
MAX_LENGTH = 100

# A URL alone, or a Markdown link reference definition `[label]: URL`.
URL = r"\s*(?:\[[^\]\n]+\]:\s*)?<?https?://\S+?>?\s*"
URL_CONTENT = re.compile(URL)
# A line that holds only a URL, optionally after a comment opener or before a closer.
URL_LINE = re.compile(r"\s*(?:--|/--|/-!|/-)?" + URL + r"(?:-/)?\s*")

RAW_STRING = re.compile(r'r(#*)"')
CHAR_LITERAL = re.compile(r"'(?:\\(?:u\{[0-9A-Fa-f]+\}|x[0-9A-Fa-f]{2}|.)|[^\\'\n])'")
LIST_ITEM = re.compile(r"(?:[-*+]|\d+[.)])(?:\s|$)")
FENCE = re.compile(r"(```|~~~)")
# A Markdown link reference definition `[label]: target`.
REFERENCE = re.compile(r"\[[^\]\n]+\]:\s")
# The end of a sentence: a full stop, a question mark, an exclamation mark or a colon.
# Closing brackets, quotes or emphasis may follow it.
SENTENCE_END = re.compile(r"[.?!:][)\]\"'`*_]*$")

RULES = ("length", "statement", "touching", "wrap")

# A statement of at least this many lines carries comments that say its parts in words.
STATEMENT_LINES = 8
# The attributes and modifiers before the keyword of a declaration.
MODIFIERS = (
    r"(?:@\[[^\]\n]*\]\s*)*"
    r"(?:(?:private|protected|public|nonrec|noncomputable|partial|unsafe|meta)\s+)*"
)
# The start of a theorem.
THEOREM = re.compile(MODIFIERS + r"(?:theorem|lemma)\s")
# A line that starts a new command, past the end of any statement above it.
DECLARATION = re.compile(
    MODIFIERS
    + r"(?:@\[|theorem|lemma|def|abbrev|instance|structure|inductive|class|example|opaque|axiom"
    r"|end|namespace|section|variable|open|set_option|mutual|attribute|universe)\b"
)
OPENERS = "([{⟨⦃"
CLOSERS = ")]}⟩⦄"
# The tokens that delimit the parts of a statement, in code with its comments blanked out.
STATEMENT_TOKEN = re.compile(
    r":=|::|:|←|->|[|λ→∀∃]|(?<![\w'.!?])(?:letI?|haveI?|match|fun)(?![\w'!?])|[([{⟨⦃)\]}⟩⦄]"
)
# `where` at the end of a line, which ends the statement of a structure instance.
WHERE = re.compile(r"\swhere\s*$")
# A match arm at the start of a line, which ends a statement whose proof matches on patterns.
ARM = re.compile(r"\|(?:\s|$)")
# The operators at the end of a line that join two parts of a conclusion.
JOINS = ("∧", "∨", "↔")
# Joins nested deeper than this, inside brackets, join terms rather than parts.
JOIN_DEPTH = 1
# A sign that a binder type is a proposition; `=>`, `->`, `<-`, `<|` and `|>` are not.
# A `∀` alone is not one, since `∀ i, Fin (k i)` is a type of functions.
PROPOSITION = re.compile(r"=(?!>)|[≠≤≥∈∉∧∨¬↔∃⊆]|<(?![-|])|(?<![-=|])>")
# A subtype `{x // p x}` and the types `ℝ≥0` and `ℝ≥0∞` name types, whatever signs they hold.
VALUE_TYPE = re.compile(r"\{[^{}]*//[^{}]*\}|ℝ≥0∞?")
# An operator after a joined line that makes that line a premise, a side of an iff or a condition.
# A binder before it takes the rest of the line as its body.
PREMISE = re.compile(r"→|->|↔|[∀∃λ]|(?<![\w'.])(?:then|else|fun)(?![\w'!?])|[([{⟨⦃)\]}⟩⦄]")


@dataclass(frozen=True)
class Finding:
    """A layout finding at a line of a file."""

    path: str
    line: int
    message: str


def is_ident(char: str) -> bool:
    """Whether a character can continue a Lean identifier."""
    return char.isalnum() or char in "_'!?"


def comments(text: str) -> list[list[tuple[int, str]]]:
    """
    The comments of a Lean file, each as a list of (line number, content) pairs.

    A block comment `/- … -/`, `/-- … -/` or `/-! … -/` is one comment, without its markers.
    Block comments nest.

    Line comments `--` on consecutive lines, each alone on its line, form one comment.
    A line comment after code is a comment of its own.

    Strings, raw strings and character literals are skipped, so a `--` inside them is not a comment.
    """
    found: list[list[tuple[int, str]]] = []
    run: list[tuple[int, str]] = []
    index, line, length = 0, 1, len(text)

    def flush() -> None:
        if run:
            found.append(run.copy())
            run.clear()

    while index < length:
        char = text[index]
        if char == "\n":
            line += 1
            index += 1
            continue
        if text.startswith("/-", index):
            flush()
            opener = 3 if text.startswith(("/--", "/-!"), index) else 2
            cursor, closed = block_comment_end(text, index)
            body = text[index + opener : cursor - 2 if closed else cursor]
            found.append([(line + k, part) for k, part in enumerate(body.split("\n"))])
            line += text.count("\n", index, cursor)
            index = cursor
            continue
        if text.startswith("--", index):
            end = text.find("\n", index)
            end = length if end < 0 else end
            content = text[index + 2 : end]
            if text[text.rfind("\n", 0, index) + 1 : index].strip():
                flush()
                found.append([(line, content)])
            else:
                if run and run[-1][0] != line - 1:
                    flush()
                run.append((line, content))
            index = end
            continue
        if char.isspace():
            index += 1
            continue
        if run and run[-1][0] != line:
            flush()
        end = literal_end(text, index)
        if end is None:
            index += 1
            continue
        line += text.count("\n", index, end)
        index = end
    flush()
    return found


def literal_end(text: str, index: int) -> int | None:
    """The end of the string, raw string or character literal at an index, if one starts there."""
    length = len(text)
    previous = text[index - 1] if index else ""
    raw = RAW_STRING.match(text, index)
    if raw and not is_ident(previous):
        close = '"' + raw.group(1)
        end = text.find(close, raw.end())
        return length if end < 0 else end + len(close)
    if text[index] == '"':
        end = index + 1
        while end < length and text[end] != '"':
            end += 2 if text[end] == "\\" else 1
        return min(end + 1, length)
    if text[index] == "'" and not is_ident(previous):
        literal = CHAR_LITERAL.match(text, index)
        return literal.end() if literal else None
    return None


def block_comment_end(text: str, index: int) -> tuple[int, bool]:
    """The end of the block comment that opens at an index, and whether it closes; they nest."""
    cursor, depth = index + 2, 1
    while cursor < len(text) and depth:
        if text.startswith("/-", cursor):
            depth, cursor = depth + 1, cursor + 2
        elif text.startswith("-/", cursor):
            depth, cursor = depth - 1, cursor + 2
        else:
            cursor += 1
    return cursor, depth == 0


def code_lines(text: str) -> list[str]:
    """
    The lines of a Lean file with each comment, string and character literal blanked out.

    Every blanked character becomes a space, so columns and line numbers stay the same.
    """
    out = list(text)
    index, length = 0, len(text)
    while index < length:
        if text.startswith("/-", index):
            end, _ = block_comment_end(text, index)
        elif text.startswith("--", index):
            end = text.find("\n", index)
            end = length if end < 0 else end
        else:
            end = literal_end(text, index)
            if end is None:
                index += 1
                continue
        for k in range(index, end):
            if out[k] != "\n":
                out[k] = " "
        index = end
    return "".join(out).split("\n")


def indentation(content: str) -> int:
    """The number of spaces at the start of a line."""
    return len(content) - len(content.lstrip(" "))


def sentence_lines(comment: list[tuple[int, str]]) -> list[tuple[int, bool]]:
    """
    Each line of a comment, with whether it is a sentence line.

    A sentence line holds a letter or a digit.
    It is not a heading, a table row, a URL alone or a link reference definition.
    It is not a list item or its continuation, and not a line of a fenced or an indented code block.

    Indented code is indented by four spaces more than the least indented line after the first.
    """
    rest = [content for _, content in comment[1:] if content.strip()]
    base = min(map(indentation, rest), default=0)
    out = []
    in_fence = in_list = False
    for number, content in comment:
        stripped = content.strip()
        if FENCE.match(stripped):
            in_fence = not in_fence
            out.append((number, False))
            continue
        if not stripped:
            in_list = False
        elif LIST_ITEM.match(stripped):
            in_list = True
        code = in_fence or (number != comment[0][0] and indentation(content) >= base + 4)
        sentence = (
            bool(stripped)
            and not code
            and not in_list
            and not stripped.startswith(("#", "|"))
            and not URL_CONTENT.fullmatch(content)
            and any(c.isalnum() for c in stripped)
        )
        out.append((number, sentence))
    return out


def wrapped_lines(
    comment: list[tuple[int, str]], line_comment: bool = False
) -> list[tuple[int, int]]:
    """
    Each pair of lines of a comment where a sentence runs from the first line onto the second.

    The first line is prose that does not end a sentence, and the second line continues it.
    Prose is any line with a letter or a digit that is not a heading, a table row or a reference.

    A blank line, a fenced or indented code block, and a line that is not prose end a paragraph.
    A new list item continues nothing.
    In a run of line comments, the first line also sets the indentation of the code.
    """
    rest = [content for _, content in comment[0 if line_comment else 1 :] if content.strip()]
    base = min(map(indentation, rest), default=0)
    out = []
    in_fence = False
    # The previous prose line of the paragraph, when it does not end a sentence.
    open_line: int | None = None
    for number, content in comment:
        stripped = content.strip()
        if FENCE.match(stripped):
            in_fence = not in_fence
            open_line = None
            continue
        first = number == comment[0][0] and not line_comment
        code = in_fence or (not first and indentation(content) >= base + 4)
        prose = (
            bool(stripped)
            and not code
            and not stripped.startswith(("#", "|"))
            and not REFERENCE.match(stripped)
            and any(c.isalnum() for c in stripped)
        )
        if not prose:
            open_line = None
            continue
        if open_line is not None and not LIST_ITEM.match(stripped):
            out.append((open_line, number))
        open_line = None if SENTENCE_END.search(stripped) else number
    return out


def check_text(
    path: str, text: str, changed: set[int] | None, rules: tuple[str, ...] = RULES
) -> list[Finding]:
    """The findings of the rules on the changed lines of one Lean file; `None` means every line."""

    def is_changed(number: int) -> bool:
        return changed is None or number in changed

    found = []
    if "length" in rules:
        for number, content in enumerate(text.split("\n"), start=1):
            if is_changed(number) and len(content) > MAX_LENGTH and not URL_LINE.fullmatch(content):
                message = f"line has {len(content)} characters, more than {MAX_LENGTH}"
                found.append(Finding(path, number, message))
    # A pair of lines fails when the branch changes at least one of them.
    source = text.split("\n")
    for comment in comments(text):
        line_comment = source[comment[0][0] - 1].lstrip().startswith("--")
        wrapped = wrapped_lines(comment, line_comment) if "wrap" in rules else []
        for first, second in wrapped:
            if is_changed(first) or is_changed(second):
                message = "sentence runs onto this line; give each sentence a line of its own"
                found.append(Finding(path, second, message))
        if "touching" not in rules:
            continue
        lines = sentence_lines(comment)
        for (first, first_sentence), (second, second_sentence) in pairwise(lines):
            # A wrapped sentence is already a finding of the wrap rule.
            if (first, second) in wrapped:
                continue
            if first_sentence and second_sentence and (is_changed(first) or is_changed(second)):
                found.append(
                    Finding(
                        path,
                        second,
                        "comment has two sentence lines in a row; put a blank line between them",
                    )
                )
    if "statement" in rules:
        found += uncommented_statements(path, source, is_changed)
    return sorted(found, key=lambda f: f.line)


# The kind of a part of a statement: a hypothesis, or a part of the conclusion.
type Part = Literal["hypothesis", "conclusion"]


@dataclass(frozen=True, slots=True)
class Statement:
    """The lines of a theorem statement, from the theorem line to the line that ends it."""

    # The first and the last line, counted from 0.
    start: int
    end: int
    # The top-level colon before the conclusion, as (line, column), if the statement has one.
    colon: tuple[int, int] | None
    # The bracket depth at the start and at the end of each line.
    depth_before: dict[int, int]
    depth_after: dict[int, int]
    # The lines that end in a negated bracket, or in one with a binder, an arrow or a set-builder.
    # A join at the end of such a line stays inside one fact.
    in_term: frozenset[int]


def parse_statement(code: list[str], start: int) -> Statement | None:
    """
    The statement of the theorem at a line, or `None` when its end is not found.

    It ends at the first top-level `:=` that no `let` or `have` of the statement takes.
    It also ends at a `where` at the end of a line.
    Without a top-level `match` in the statement, it ends before the first match arm of a proof.
    """
    depth = 0
    colon: tuple[int, int] | None = None
    # The depths of the `let` and `have` that wait for their `:=`.
    pending: list[int] = []
    matches = 0
    # Each open bracket as (opener, index).
    # A bracket that holds a function, a quantifier, an implication or a set is marked.
    # A negated bracket is marked too.
    stack: list[tuple[str, int]] = []
    marked: set[int] = set()
    brackets = 0
    before: dict[int, int] = {}
    after: dict[int, int] = {}
    innermost: dict[int, int] = {}

    def finish(end: int) -> Statement:
        in_term = frozenset(line for line, bracket in innermost.items() if bracket in marked)
        return Statement(start, end, colon, before, after, in_term)

    for number in range(start, len(code)):
        line = code[number]
        if number > start:
            if DECLARATION.match(line):
                return None
            if depth == 0 and not matches and ARM.match(line.lstrip()):
                end = number - 1
                while not code[end].strip():
                    end -= 1
                return finish(end)
        before[number] = depth
        for token in STATEMENT_TOKEN.finditer(line):
            text = token.group()
            if text in OPENERS:
                stack.append((text, brackets))
                # A join inside a negated bracket stays inside one fact.
                if line[: token.start()].rstrip().endswith("¬"):
                    marked.add(brackets)
                brackets += 1
                depth += 1
            elif text in CLOSERS:
                if stack:
                    stack.pop()
                depth -= 1
            elif text in ("fun", "λ", "∀", "∃", "→", "->"):
                marked.update(bracket for _, bracket in stack)
            elif text == "|":
                marked.update(bracket for opener, bracket in stack if opener == "{")
            elif text in ("let", "have", "letI", "haveI"):
                # `let x ← e` in a `do` block or a probability takes no `:=`.
                rest = re.search(r":=|←", line[token.end() :])
                if not (rest and rest.group() == "←"):
                    pending.append(depth)
            elif text == "match" and depth == 0:
                matches += 1
            elif text == ":" and depth == 0 and colon is None and not pending:
                colon = (number, token.start())
            elif text == ":=":
                if pending and pending[-1] == depth:
                    pending.pop()
                elif depth == 0:
                    after[number] = depth
                    return finish(number)
        after[number] = depth
        if stack:
            innermost[number] = stack[-1][1]
        if depth == 0 and not pending and WHERE.search(line):
            return finish(number)
    return None


def binder_groups(code: list[str], number: int, stop: int) -> list[tuple[str, str]]:
    """
    The bracketed binders that open on a line before a column, each as (opener, contents).

    A binder that goes on over the next lines is read to its closing bracket.
    """
    groups: list[tuple[str, str]] = []
    depth, opener = 0, ""
    contents: list[str] = []
    for line in range(number, len(code)):
        text = code[line][:stop] if line == number else code[line]
        for char in text:
            if depth == 0:
                if char in OPENERS:
                    depth, opener, contents = 1, char, []
                continue
            if char in OPENERS:
                depth += 1
            elif char in CLOSERS:
                depth -= 1
                if depth == 0:
                    groups.append((opener, "".join(contents)))
                    # A binder of the first line closes on a later line, whose rest is not read.
                    if line > number:
                        return groups
                    continue
            contents.append(char)
        if depth == 0:
            return groups
        contents.append(" ")
    return groups


def assumes(opener: str, contents: str) -> bool:
    """Whether a binder assumes a proposition, rather than naming a value or an instance."""
    if opener not in "({⦃":
        return False
    _, colon, kind = contents.partition(":")
    if not colon:
        return False
    # A default value follows the type after `:=`.
    kind = kind.split(":=")[0]
    return bool(PROPOSITION.search(VALUE_TYPE.sub("", kind)))


def premise(line: str) -> bool:
    """Whether a joined line holds, outside its own brackets, an operator that binds looser."""
    depth = 0
    for token in PREMISE.finditer(line):
        text = token.group()
        if text in OPENERS:
            depth += 1
        elif text in CLOSERS:
            depth -= 1
        elif depth <= 0:
            return text not in ("∀", "∃", "λ", "fun")
    return False


def statement_parts(code: list[str], statement: Statement) -> dict[int, Part]:
    """
    The lines of a statement that start a part, each with its kind: "hypothesis" or "conclusion".

    A hypothesis line opens a binder that assumes a proposition; the theorem line is exempt.
    A conclusion part starts the conclusion on its own line, or follows a line ending with a join.
    """
    parts: dict[int, Part] = {}
    colon = statement.colon
    previous = statement.start
    for number in range(statement.start + 1, statement.end + 1):
        line = code[number]
        stripped = line.lstrip()
        if not stripped:
            continue
        column = len(line) - len(stripped)
        top = statement.depth_before[number] == 0
        if colon is None or (number, column) < colon:
            stop = colon[1] if colon and colon[0] == number else len(line)
            groups = binder_groups(code, number, stop)
            if top and stripped[0] in "({⦃" and any(assumes(*group) for group in groups):
                parts[number] = "hypothesis"
        else:
            joined = (
                previous >= colon[0]
                and code[previous].rstrip().endswith(JOINS)
                and statement.depth_after[previous] <= JOIN_DEPTH
                and previous not in statement.in_term
                and not premise(line)
            )
            first = (number, column) == colon or (
                previous == colon[0] and not code[previous][colon[1] + 1 :].strip()
            )
            if joined or first:
                parts[number] = "conclusion"
        previous = number
    return parts


PART_MESSAGES: dict[Part, str] = {
    "hypothesis": (
        "hypothesis has no comment above it; put a one-line comment above each hypothesis"
    ),
    "conclusion": (
        "part of the conclusion has no comment above it; "
        "put a one-line comment above each part of the conclusion"
    ),
}


def uncommented_statements(
    path: str, source: list[str], is_changed: Callable[[int], bool]
) -> list[Finding]:
    """
    The new or changed long theorem statements that hold no comment line, or a part without one.

    A part has a comment line directly above it, blank lines skipped.
    A part of the conclusion may instead follow a commented one, in a tight group.
    """
    found = []
    code = code_lines("\n".join(source))
    for index, content in enumerate(code):
        if not THEOREM.match(content.lstrip()):
            continue
        statement = parse_statement(code, index)
        if statement is None:
            continue
        lines = source[index : statement.end + 1]
        changed = any(is_changed(number) for number in range(index + 1, statement.end + 2))
        if len(lines) < STATEMENT_LINES or not changed:
            continue
        if not any(line.lstrip().startswith("--") for line in lines):
            message = (
                f"statement has {len(lines)} lines and no comment; "
                "put a comment above each hypothesis and each part of the conclusion"
            )
            found.append(Finding(path, index + 1, message))
            continue
        parts = statement_parts(code, statement)
        satisfied: set[int] = set()
        for number, kind in parts.items():
            if commented_part(source, parts, satisfied, statement, number):
                satisfied.add(number)
            elif is_changed(number + 1):
                found.append(Finding(path, number + 1, PART_MESSAGES[kind]))
    return found


def commented_part(
    source: list[str],
    parts: dict[int, Part],
    satisfied: set[int],
    statement: Statement,
    number: int,
) -> bool:
    """Whether a part of a statement has a comment above it, or joins a commented tight group."""
    above = number - 1
    while above > statement.start and not source[above].strip():
        above -= 1
    if source[above].lstrip().startswith("--"):
        return True
    if parts[number] != "conclusion" or statement.colon is None:
        return False
    # A tight group: the nearest part above, past continuation lines, is a commented conclusion.
    # The parts are checked in line order, so that part is already in `satisfied`.
    # A comment above a continuation line of the conclusion also keeps the group.
    while above >= statement.colon[0] and above > statement.start:
        if source[above].lstrip().startswith("--"):
            return True
        if above in parts:
            return parts[above] == "conclusion" and above in satisfied
        above -= 1
    return False


def is_lean(path: str) -> bool:
    """Return whether a path names a Lean file."""
    return path.endswith(".lean")


def readable(path: str) -> bool:
    """Return whether a path that git lists is a regular file of the checkout."""
    # A symbolic link may point outside the checkout, or at a device that never ends.
    # A tracked file deleted from the working tree is still listed.
    file = ROOT / path
    return file.is_file() and not file.is_symlink()


def main(argv: list[str]) -> int:
    """Print the layout findings of the files, and return the exit code."""
    parser = argparse.ArgumentParser(description=__doc__.strip().split("\n")[0])
    parser.add_argument("--base", help="check the lines changed since the merge base with BASE")
    parser.add_argument("--all", action="store_true", help="check every tracked Lean file")
    parser.add_argument("files", nargs="*", help="check every line of these files")
    parser.add_argument(
        "--rule",
        action="append",
        choices=RULES,
        help="run only this rule; repeat it to run several (default: every rule)",
    )
    parser.add_argument("--github", action="store_true", help="print GitHub annotations")
    args = parser.parse_args(argv[1:])
    if sum((bool(args.base), bool(args.files), args.all)) != 1:
        parser.error("give one of --base, --all or at least one file")
    rules = tuple(args.rule or RULES)
    root = ROOT
    targets: list[tuple[str, set[int] | None]]
    try:
        if args.base:
            # A Lean file that git does not track yet is new, so each of its lines is added.
            added = added_lines(ROOT, args.base, is_lean) | untracked_lines(ROOT, is_lean)
            targets = [(path, lines) for path, lines in sorted(added.items()) if readable(path)]
        elif args.all:
            tracked = git(ROOT, "ls-files", "-z", "--", "*.lean")
            paths = sorted(filter(None, tracked.split("\0")))
            targets = [(path, None) for path in paths if readable(path)]
        else:
            targets = [(name, None) for name in args.files]
            root = Path.cwd()
    except GitError as error:
        parser.error(str(error))
    found = []
    for path, lines in targets:
        found += check_text(path, (root / path).read_text(encoding="utf-8"), lines, rules)
    for item in found:
        if args.github:
            print(f"::error file={item.path},line={item.line},title=Lean layout::{item.message}")
        else:
            print(f"{item.path}:{item.line}: {item.message}")
    print(f"{len(found)} layout finding(s)." if found else "No layout findings.")
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
