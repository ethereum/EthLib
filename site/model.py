"""Turn the extracted declarations into the JSON pages that the site renders."""

import argparse
import bisect
import difflib
import gzip
import hashlib
import json
import os
import re
import subprocess
from collections import Counter, defaultdict
from collections.abc import Collection
from dataclasses import dataclass, field
from itertools import batched
from pathlib import Path
from typing import Any

type Json = dict[str, Any]

SITE = Path(__file__).resolve().parent
ROOT = SITE.parent
ILEAN = ROOT / ".lake" / "build" / "lib" / "lean"
REPO = "ethereum/EthLib"
CHARACTERIZES = ROOT / "coverage" / "characterizes.txt"

# The kinds that a page shows as a definition.
DEFINITION_KINDS = {"def", "constant", "type", "inductive", "structure", "opaque", "instance"}
# The kinds of definitions that a theorem is about first, before the types and constants.
FUNCTION_KINDS = {"def", "opaque"}
# The kinds of definitions that a theorem can be about; a statement uses an instance by notation.
SUBJECT_KINDS = DEFINITION_KINDS - {"instance"}
# The axioms of Lean's logic; any other axiom is worth a warning.
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
# The packages whose declarations the Mathlib documentation shows, core Lean included.
MATHLIB_DOCS = "https://leanprover-community.github.io/mathlib4_docs"
DOCUMENTED = ("Mathlib.", "Init.", "Std.", "Lean.", "Batteries.", "Aesop.", "Qq.", "Plausible.")
REFERENCE_LINK = re.compile(r"\[([^\]]+)\]\[[^\]]*\]")
WORD = re.compile(r"[\w.'!?]+")
# A character literal, with an escape such as `'\n'` or `'\x41'`.
CHAR = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'])'")
# A line that starts a proof that a recursion terminates.
TERMINATION = re.compile(r"\s*(termination_by|decreasing_by)\b")
# A proof by tactics, after the `:=` of a declaration.
BY = re.compile(r"\s*by\b")
# The `|` that follows a `fun` of alternatives.
BAR = re.compile(r"\s*\|")


def git(*args: str) -> str:
    """Run git in the repository and return its output."""
    done = subprocess.run(["git", *args], cwd=ROOT, check=True, capture_output=True, text=True)
    return done.stdout.strip()


def is_proof_module(name: str) -> bool:
    """Whether a module holds proofs rather than specification."""
    return ".Proofs." in name or name.endswith(".Proofs")


def short(name: str) -> str:
    """The last component of a name."""
    return name.rsplit(".", 1)[-1]


def module_doc(source: str) -> tuple[str, str]:
    """The heading and the body of the module doc comment `/-! ... -/` of a source."""
    found = re.search(r"/-!(.*?)-/", source, re.S)
    if not found:
        return "", ""
    lines = found.group(1).strip().split("\n")
    if lines[0].startswith("#"):
        return lines[0].lstrip("# ").strip(), "\n".join(lines[1:]).strip()
    return "", "\n".join(lines).strip()


def skip_doc(text: str, i: int) -> int:
    """The index after a doc comment that starts at `i`, and after the blank space that follows."""
    while i < len(text) and text[i].isspace():
        i += 1
    if text.startswith("/--", i):
        depth, i = 1, i + 3
        while i < len(text) and depth:
            if text.startswith("/-", i):
                depth, i = depth + 1, i + 2
            elif text.startswith("-/", i):
                depth, i = depth - 1, i + 2
            else:
                i += 1
        while i < len(text) and text[i].isspace():
            i += 1
    return i


def statement_end(text: str, i: int, stop: int) -> int:
    """The index where the statement of a theorem ends, before its proof."""
    # The proof starts at the first `:=`, `|` or `where` outside brackets, comments and strings.
    depth = 0
    # A `let` or `have` inside the statement owns the next `:=`, or the next `←` of a bind.
    pending = 0
    # After a `match`, or a `fun` of alternatives, a `|` that starts a line is one more alternative.
    alternatives = False
    while i < stop:
        if text.startswith("--", i):
            newline = text.find("\n", i)
            i = stop if newline < 0 else newline
            continue
        if text.startswith("/-", i):
            close = text.find("-/", i)
            i = stop if close < 0 else close + 2
            continue
        char = text[i]
        # A character literal, such as `'['` or `'"'`, and not the prime of a name such as `x'`.
        literal = CHAR.match(text, i) if char == "'" and not text[i - 1 : i].isalnum() else None
        if literal:
            i = literal.end()
            continue
        if char == '"':
            close = i + 1
            while close < stop and text[close] != '"':
                close += 2 if text[close] == "\\" else 1
            i = close + 1
            continue
        if char in "([{⟨":
            depth += 1
        elif char in ")]}⟩":
            depth -= 1
        elif depth == 0:
            word = WORD.match(text, i) if char.isalpha() and not text[i - 1 : i].isalnum() else None
            if word and word.group() in {"let", "have"}:
                pending += 1
            elif word and word.group() == "where":
                return i
            elif word and (
                word.group() == "match" or (word.group() == "fun" and BAR.match(text, word.end()))
            ):
                alternatives = True
            elif text.startswith(":=", i):
                if not pending:
                    return i
                pending -= 1
            elif char == "←" and pending:
                pending -= 1
            elif char == "|" and not alternatives:
                # A `|` that starts a line starts the equations of the proof.
                before = i - 1
                while before >= 0 and text[before] == " ":
                    before -= 1
                if before >= 0 and text[before] == "\n":
                    return before
            if word:
                i = word.end()
                continue
        i += 1
    return stop


def definition_end(text: str, start: int, stop: int) -> int:
    """The index where a definition ends, before the proofs that its recursion terminates."""
    # A body of tactics, such as that of an instance that decides a proposition, is a proof too.
    statement = statement_end(text, start, stop)
    if text.startswith(":=", statement) and BY.match(text, statement + 2):
        return statement
    # Each termination proof starts a line, and its own lines are indented further.
    # Proofs that more of the definition follows, such as a `where`, stay.
    lines = text[start:stop].split("\n")
    at = start + len(lines[0]) + 1
    for index, line in enumerate(lines[1:], 1):
        indent = len(line) - len(line.lstrip())
        if TERMINATION.match(line):
            rest = lines[index + 1 :]
            if all(
                not r.strip() or TERMINATION.match(r) or len(r) - len(r.lstrip()) > indent
                for r in rest
            ):
                return at
        at += len(line) + 1
    return stop


@dataclass(frozen=True)
class Ref:
    """A reference of a `.ilean` file on one line: 0-based line, columns and the constant."""

    line: int
    start: int
    end: int
    # None for a local variable.
    const: str | None


class Source:
    """One module: its source text, the ranges of its declarations and its references."""

    def __init__(self, name: str) -> None:
        """Read the source and the `.ilean` file of a module."""
        self.name = name
        self.path = name.replace(".", "/") + ".lean"
        self.text = (ROOT / self.path).read_text()
        self.lines = self.text.split("\n")
        self.starts = [0]
        for line in self.lines:
            self.starts.append(self.starts[-1] + len(line) + 1)
        path = (ILEAN / self.path).with_suffix(".ilean")
        ilean = json.loads(path.read_text())
        # Lean v4.37.0, Lean/Server/References.lean, `Ilean.version`; another module is stale.
        version, module = ilean.get("version"), ilean.get("module")
        if version != 6 or module != name:
            raise SystemExit(f"{path} is version {version} of {module}, not version 6 of {name}.")
        self.ranges: dict[str, list[int]] = ilean["decls"]
        # The references inside each declaration, as the `.ilean` file groups them.
        self.refs: dict[str, list[Ref]] = defaultdict(list)
        # Lean v4.37.0, Lean/Data/Lsp/Internal.lean, `ToJson ModuleRefs`: identifier, `RefInfo`.
        for (kind, _, target), entry in batched(ilean["references"], 2):
            # Tag 0 names a constant and tag 1 a local variable.
            const = target if kind == 0 else None
            for spot in entry["usages"]:
                if spot[0] == spot[2] and len(spot) > 4:
                    self.refs[spot[4]].append(Ref(spot[0], spot[1], spot[3], const))
        self.heading, self.doc = module_doc(self.text)

    def offset(self, line: int, col: int) -> int:
        """The index in the source of a 0-based position."""
        return self.starts[line] + col

    def line_of(self, offset: int) -> int:
        """The 0-based line of an index in the source."""
        return bisect.bisect_right(self.starts, offset) - 1

    def snippet(self, name: str, statement_only: bool) -> Json:
        """The source of a declaration without its doc comment, with its references."""
        r = self.ranges[name]
        start = skip_doc(self.text, self.offset(r[0], r[1]))
        stop = self.offset(r[2], r[3])
        if statement_only:
            stop = statement_end(self.text, start, stop)
        else:
            stop = definition_end(self.text, start, stop)
        # The snippet starts at the beginning of its line, so its indentation stays.
        first = self.line_of(start)
        begin = self.starts[first]
        text = self.text[begin:stop].rstrip()
        end = begin + len(text)
        # Each reference is `[start, end, constant]`, as indices into the text of the snippet.
        refs = []
        for ref in self.refs.get(name, []):
            at = self.offset(ref.line, ref.start)
            if begin <= at and self.offset(ref.line, ref.end) <= end:
                refs.append([at - begin, self.offset(ref.line, ref.end) - begin, ref.const])
        refs.sort(key=lambda ref: ref[0])
        return {"text": text, "line": first + 1, "refs": refs}

    def lines_of(self, name: str) -> tuple[int, int]:
        """The first and last 1-based lines of a declaration, its doc comment included."""
        r = self.ranges[name]
        return r[0] + 1, r[2] + 1


@dataclass(frozen=True)
class Commit:
    """The commit that a build shows, and where its files are on GitHub."""

    sha: str
    branch: str
    date: str
    subject: str

    def blob(self, path: str, first: int | None = None, last: int | None = None) -> str:
        """A link to a file, or to some of its lines, at this commit."""
        lines = f"#L{first}-L{last}" if first is not None else ""
        return f"https://github.com/{REPO}/blob/{self.sha}/{path}{lines}"

    def json(self) -> Json:
        """What the pages show about the commit."""
        return {
            "repo": REPO,
            "sha": self.sha,
            "branch": self.branch,
            "date": self.date,
            "subject": self.subject,
        }


def read_commit() -> Commit:
    """The commit of the checkout; CI names the commit and the branch, which it checks out apart."""
    branch = os.environ.get("SITE_BRANCH") or git("rev-parse", "--abbrev-ref", "HEAD")
    return Commit(
        sha=os.environ.get("SITE_SHA") or git("rev-parse", "HEAD"),
        branch="" if branch == "HEAD" else branch,
        date=git("log", "-1", "--format=%cI"),
        subject=git("log", "-1", "--format=%s"),
    )


def read_lines(path: Path) -> list[Json]:
    """The JSON values of a file of JSON lines."""
    return [json.loads(line) for line in path.read_text().splitlines() if line]


def read_characterizations() -> dict[str, str]:
    """The theorem that states the main contract of each rule, from `coverage/characterizes.txt`."""
    out: dict[str, str] = {}
    if CHARACTERIZES.exists():
        for line in CHARACTERIZES.read_text().splitlines():
            parts = line.split()
            if len(parts) == 2 and not line.startswith("#"):
                out[parts[1]] = parts[0]
    return out


@dataclass
class Library:
    """Every extracted declaration, on the page of its module or of the module that it mirrors."""

    decls: dict[str, Json]
    symbols: dict[str, Json]
    # The modules that the site shows.
    modules: Collection[str]
    characterizes: dict[str, str]
    # The page of each declaration that a page shows.
    page_of: dict[str, str] = field(default_factory=dict)

    # The proof modules that each specification module shows, after its own declarations.
    proofs_of: dict[str, list[str]] = field(default_factory=lambda: defaultdict(list))
    # The definition of its page that each theorem shows under, if it is about one.
    under: dict[str, str] = field(default_factory=dict)
    # The instances of classes of laws that each definition lists, on any page.
    laws_of: dict[str, list[str]] = field(default_factory=lambda: defaultdict(list))

    def __post_init__(self) -> None:
        """Record the page of each module and of each shown declaration, then place theorems."""
        for module in sorted(self.modules):
            if self.host(module) != module:
                self.proofs_of[self.host(module)].append(module)
        for name, d in self.decls.items():
            if self.is_shown(name):
                self.page_of[name] = self.host(d["module"])
        # The definitions that the module of each page declares: the subjects of its theorems.
        subjects: dict[str, set[str]] = defaultdict(set)
        for name, page in self.page_of.items():
            d = self.decls[name]
            if d["kind"] in SUBJECT_KINDS and d["module"] == page:
                subjects[page].add(name)
        theorems = [n for n in self.page_of if self.decls[n]["kind"] == "theorem"]
        # How many theorems of its page mention each subject: the fewer, the more specific.
        uses: Counter[str] = Counter(
            c
            for t in theorems
            for c in set(self.decls[t].get("typeConsts", []))
            if c in subjects[self.page_of[t]]
        )
        for t in theorems:
            subject = self.subject(t, subjects[self.page_of[t]], uses)
            if subject:
                self.under[t] = subject
        # An instance of a class of laws lists under each definition that it covers.
        # It skips the definition that it shows under already.
        for name in self.page_of:
            laws = self.decls[name].get("laws")
            for covered in laws["covers"] if laws else []:
                if (
                    covered in self.page_of
                    and self.decls[covered]["kind"] in DEFINITION_KINDS
                    and self.under.get(name) != covered
                ):
                    self.laws_of[covered].append(name)
        for names in self.laws_of.values():
            names.sort()

    def subject(self, name: str, subjects: set[str], uses: Counter[str]) -> str | None:
        """The definition of its page that a theorem is about, or none."""
        d = self.decls[name]
        # First the rule whose main contract the theorem states.
        rule = self.characterizes.get(name)
        if rule in subjects:
            return rule
        # Then the definition that the theorem is named after, such as `f` for `f_ok_iff`.
        named = [c for c in subjects if short(name).startswith(short(c) + "_")]
        if named:
            return max(named, key=lambda c: len(short(c)))
        # Then a definition that its statement mentions: a function before a type or a constant.
        # Among them, one of its conclusion, then the one that the fewest theorems mention.
        consts = list(dict.fromkeys(d.get("typeConsts", [])))
        conclusion = set(consts[: d.get("conclusion", 0)])
        mentioned = [c for c in consts if c in subjects]
        if not mentioned:
            return None
        return min(
            mentioned,
            key=lambda c: (
                self.decls[c]["kind"] not in FUNCTION_KINDS,
                c not in conclusion,
                uses[c],
                consts.index(c),
            ),
        )

    def host(self, module: str) -> str:
        """The page of a module: the specification module that it mirrors, or its own."""
        spec = mirror(module)
        if is_proof_module(module) and spec != module and spec in self.modules:
            return spec
        return module

    def is_shown(self, name: str) -> bool:
        """Whether a page shows a declaration: a public definition or theorem."""
        d = self.decls.get(name)
        if not d or d["private"]:
            return False
        return d["kind"] == "theorem" or d["kind"] in DEFINITION_KINDS


def law_text(laws: list[Json]) -> tuple[str, list[tuple[int, int, str]]]:
    """The laws of an instance as Lean code, and the constant that each reference in it names."""
    # Each law follows its doc comment, as a comment.
    lines: list[str] = []
    refs: list[tuple[int, int, str]] = []
    at = 0
    for law in laws:
        for line in (law["doc"] or "").strip().splitlines():
            lines.append(f"-- {line}".rstrip())
            at += len(lines[-1]) + 1
        refs += [(at + start, at + end, const) for start, end, const in law["refs"]]
        lines.append(law["statement"])
        at += len(law["statement"]) + 1
    return "\n".join(lines), sorted(refs)


def axioms_note(axioms: list[str]) -> list[str]:
    """The axioms of a declaration beyond those of Lean's logic."""
    return sorted(a for a in axioms if a not in STANDARD_AXIOMS)


class Pages:
    """Render the JSON of each page, with links that resolve inside one build of the site."""

    def __init__(self, lib: Library, sources: dict[str, Source], commit: Commit) -> None:
        """Keep the library, the source of each module and the commit that every page links to."""
        self.lib = lib
        self.sources = sources
        # The theorems under each definition.
        self.theorems_of: dict[str, list[str]] = defaultdict(list)
        for t, subject in lib.under.items():
            self.theorems_of[subject].append(t)
        self.commit = commit

    def href(self, name: str) -> str | None:
        """The path of a declaration from the root of the site, or its page in Mathlib's docs."""
        page = self.lib.page_of.get(name)
        if page:
            return f"{'/'.join(page.split('.')[1:])}/#{name}"
        module = (self.lib.symbols.get(name) or {}).get("module", "")
        if module.startswith(DOCUMENTED):
            return f"{MATHLIB_DOCS}/{module.replace('.', '/')}.html#{name}"
        return None

    def code(self, src: Source, name: str, used: set[str], *, statement_only: bool) -> Json:
        """A snippet whose references carry their link and the kind of what they name."""
        snippet = src.snippet(name, statement_only=statement_only)
        refs = [self.ref(start, end, const, used) for start, end, const in snippet["refs"]]
        return snippet | {"refs": refs}

    def ref(self, start: int, end: int, const: str | None, used: set[str]) -> list[Any]:
        """A reference with the kind of what it names and its link."""
        if const is None:
            return [start, end, None, "var", None]
        used.add(const)
        kind = (self.lib.decls.get(const) or self.lib.symbols.get(const) or {}).get("kind")
        return [start, end, const, kind or "const", self.href(const)]

    def theorem(self, name: str, used: set[str]) -> Json:
        """A theorem as its card shows it: the statement, never the proof."""
        d = self.lib.decls[name]
        src = self.sources[d["module"]]
        first, last = src.lines_of(name)
        rule = self.lib.characterizes.get(name)
        if rule:
            used.add(rule)
        return {
            "name": name,
            "kind": "theorem",
            "doc": d["doc"],
            "axioms": axioms_note(d["axioms"]),
            "code": self.code(src, name, used, statement_only=True),
            "characterizes": [rule, self.href(rule)] if rule else None,
            "proof": self.commit.blob(src.path, first, last),
            "lines": last - first + 1,
        }

    def law(self, name: str, used: set[str]) -> Json:
        """An instance of a class of laws, under a definition that it covers: each law."""
        d = self.lib.decls[name]
        src = self.sources[d["module"]]
        first, last = src.lines_of(name)
        laws = d["laws"]
        text, refs = law_text(laws["laws"])
        cls = laws["class"]
        used.update((name, cls))
        return {
            "name": name,
            "href": self.href(name),
            "class": [cls, self.href(cls)],
            "doc": laws["doc"],
            "axioms": axioms_note(d["axioms"]),
            "code": {
                "text": text,
                "line": 1,
                "refs": [self.ref(start, end, const, used) for start, end, const in refs],
            },
            "proof": self.commit.blob(src.path, first, last),
            "lines": last - first + 1,
        }

    def definition(self, name: str, used: set[str]) -> Json:
        """A definition with its code and the theorems of its page about it."""
        d = self.lib.decls[name]
        src = self.sources[d["module"]]
        first, last = src.lines_of(name)
        about = sorted(self.theorems_of.get(name, []), key=self.position)
        # The main contract of a rule comes first.
        about.sort(key=lambda t: self.lib.characterizes.get(t) != name)
        return {
            "name": name,
            "kind": d["kind"],
            "doc": d["doc"],
            "axioms": axioms_note(d["axioms"]),
            "code": self.code(src, name, used, statement_only=False),
            "source": self.commit.blob(src.path, first, last),
            "theorems": [self.theorem(t, used) for t in about],
            "laws": [self.law(i, used) for i in self.lib.laws_of.get(name, [])],
        }

    def position(self, name: str) -> tuple[bool, str, int]:
        """Where a declaration is: the page's own module first, then its proof modules by line."""
        module = self.lib.decls[name]["module"]
        return module != self.lib.page_of[name], module, self.sources[module].ranges[name][0]

    def items(self, module: str, used: set[str]) -> list[Json]:
        """The declarations of one module that show on their own, in the order of its file."""
        src = self.sources[module]
        names = sorted(
            (
                n
                for n in src.ranges
                if n in self.lib.page_of
                and n not in self.lib.under
                and self.lib.decls[n]["module"] == module
            ),
            key=lambda n: src.ranges[n][:2],
        )
        return [
            self.theorem(n, used)
            if self.lib.decls[n]["kind"] == "theorem"
            else self.definition(n, used)
            for n in names
        ]

    def page(self, module: str) -> tuple[Json, Json]:
        """The JSON of one page, and the symbols that its hovers show."""
        src = self.sources[module]
        used: set[str] = set()
        # The proof modules that mirror this module, each with its declarations.
        proofs = [
            {
                "module": p,
                "path": self.sources[p].path,
                "source": self.commit.blob(self.sources[p].path),
                "items": self.items(p, used),
            }
            for p in self.lib.proofs_of.get(module, [])
        ]
        page = {
            "module": module,
            "path": src.path,
            "heading": src.heading,
            "doc": src.doc,
            "proofModule": is_proof_module(module),
            "items": self.items(module, used),
            "proofs": proofs,
            "source": self.commit.blob(src.path),
        }
        symbols = {}
        for name in sorted(used):
            sym = self.lib.symbols.get(name)
            if sym:
                symbols[name] = [
                    sym["kind"],
                    sym["signature"],
                    sym["doc"],
                    sym["module"],
                    self.href(name),
                ]
        return page, symbols


def mirror(module: str) -> str:
    """The specification module that a proof module mirrors: its name without `Proofs`."""
    return ".".join(part for part in module.split(".") if part != "Proofs")


def all_items(page: Json) -> list[Json]:
    """Every declaration of a page: its own, those of its proof modules, and those under them."""
    items = page["items"] + [i for p in page["proofs"] for i in p["items"]]
    return items + [t for i in items for t in i.get("theorems", [])]


def summary(page: Json) -> Json:
    """What the navigation and the index show of a page."""
    items = all_items(page)
    theorems = [i for i in items if i["kind"] == "theorem"]
    defs = [i for i in items if i["kind"] in {"def", "opaque"}]
    title = page["heading"] if not page["heading"].startswith("`") else ""
    first = page["doc"].split("\n\n")[0].replace("\n", " ")
    return {
        "module": page["module"],
        "title": REFERENCE_LINK.sub(r"\1", title or first),
        "proof": page["proofModule"],
        "defs": len(defs),
        "types": sum(1 for i in items if i["kind"] in {"inductive", "structure"}),
        "theorems": len(theorems),
        "axioms": sorted({a for t in theorems for a in t["axioms"]}),
    }


def title(src: Source) -> str:
    """The title of a module: its heading, or the first paragraph of its doc."""
    # A heading that only names the module, such as `Base.Uint64`, says nothing.
    if src.heading and not src.heading.startswith("`"):
        return src.heading
    return REFERENCE_LINK.sub(r"\1", src.doc.split("\n\n")[0].replace("\n", " "))


def fingerprints(texts: dict[str, str], nav: list[Json]) -> dict[str, str]:
    """A digest of what each module page shows, apart from the commit, keyed by its path."""
    # A preview of a pull request leaves out each page whose digest its base build shares.
    out: dict[str, str] = {}
    for module, text in texts.items():
        # The page of a module also lists the modules under it, so their summaries count too.
        below = [n for n in nav if n["module"].startswith(module + ".")]
        digest = hashlib.sha256((text + json.dumps(below)).encode()).hexdigest()[:20]
        out["/".join(module.split(".")[1:]) + "/"] = digest
    return out


def normalized(text: str) -> str:
    """A statement without the layout of its lines, so that a reflow is no change."""
    return " ".join(text.split())


def statements(pages: list[Json]) -> dict[str, Json]:
    """Every statement and definition of the build, which a later build compares with its own."""
    out: dict[str, Json] = {}
    for page in pages:
        for item in all_items(page):
            out[item["name"]] = {"k": item["kind"], "m": page["module"], "s": item["code"]["text"]}
    return out


def word_diff(old: str, new: str) -> list[list[str]]:
    """The changes from one statement to another, as `[op, text]` with op `=`, `-` or `+`."""
    a, b = re.findall(r"\s+|\w+|\W", old), re.findall(r"\s+|\w+|\W", new)
    out: list[list[str]] = []
    for op, i1, i2, j1, j2 in difflib.SequenceMatcher(None, a, b, autojunk=False).get_opcodes():
        if op == "equal":
            out.append(["=", "".join(a[i1:i2])])
            continue
        if i2 > i1:
            out.append(["-", "".join(a[i1:i2])])
        if j2 > j1:
            out.append(["+", "".join(b[j1:j2])])
    return out


def changes(base: Json, head: dict[str, Json]) -> Json:
    """The statements that differ between the build of a base branch and this build."""
    old: dict[str, Json] = base["statements"]
    added = sorted(n for n in head if n not in old)
    removed = sorted(n for n in old if n not in head)
    changed = sorted(
        n for n in head if n in old and normalized(head[n]["s"]) != normalized(old[n]["s"])
    )
    return {
        "base": base["git"],
        "added": [{"name": n} | head[n] for n in added],
        "removed": [{"name": n} | old[n] for n in removed],
        "changed": [
            {
                "name": n,
                "k": head[n]["k"],
                "m": head[n]["m"],
                "diff": word_diff(old[n]["s"], head[n]["s"]),
            }
            for n in changed
        ],
    }


def main() -> None:
    """Write the pages, the navigation, the hover symbols and the statements of this build."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", type=Path, help="the directory that the extractor wrote")
    parser.add_argument("out", type=Path, help="the directory of the model")
    parser.add_argument("--base", type=Path, help="the statements of the base branch, gzipped")
    args = parser.parse_args()
    modules: list[str] = json.loads((args.data / "modules.json").read_text())
    # A module that no root imports would have no page, so the build stops instead.
    tracked = {
        f.removesuffix(".lean").replace("/", ".") for f in git("ls-files", "EthLib/*.lean").split()
    }
    missing = sorted(m for m in tracked - set(modules) if "Exports" not in m.split("."))
    if missing:
        raise SystemExit(
            f"No root imports {len(missing)} modules, such as {', '.join(missing[:3])}."
        )
    decls = {d["name"]: d for d in read_lines(args.data / "decls.jsonl")}
    symbols = {s["name"]: s for s in read_lines(args.data / "symbols.jsonl")}
    sources = {m: Source(m) for m in modules}
    lib = Library(decls, symbols, sources.keys(), read_characterizations())
    commit = read_commit()
    render = Pages(lib, sources, commit)
    (args.out / "pages").mkdir(parents=True, exist_ok=True)
    (args.out / "symbols").mkdir(parents=True, exist_ok=True)
    # A proof module that mirrors a specification module shows on its page, not on one of its own.
    rendered = [render.page(module) for module in modules if lib.host(module) == module]
    written = [(page, syms) for page, syms in rendered if all_items(page)]
    texts: dict[str, str] = {}
    for page, syms in written:
        module = page["module"]
        text, syms_text = json.dumps(page, ensure_ascii=False), json.dumps(syms, ensure_ascii=False)
        (args.out / "pages" / f"{module}.json").write_text(text)
        (args.out / "symbols" / f"{module}.json").write_text(syms_text)
        texts[module] = text.replace(commit.sha, "") + syms_text
    pages = [page for page, _ in written]
    nav = [summary(p) for p in pages]
    head = statements(pages)
    # Every shown declaration has exactly one place on the site.
    lost = sorted(set(lib.page_of) - set(head))
    if lost:
        raise SystemExit(f"{len(lost)} declarations have no page, such as {', '.join(lost[:3])}.")
    if sum(len(all_items(p)) for p in pages) != len(head):
        raise SystemExit("A declaration shows on two pages.")
    # The title of each module without a page, such as `EthLib.Consensus`, for its folder.
    titles = {m: title(sources[m]) for m in modules if m not in texts and title(sources[m])}
    site = {"git": commit.json(), "nav": nav, "titles": titles}
    (args.out / "site.json").write_text(json.dumps(site, ensure_ascii=False))
    (args.out / "pages.json").write_text(json.dumps(fingerprints(texts, nav), indent=0))
    (args.out / "build.json").write_text(json.dumps(commit.json()))
    with gzip.open(args.out / "statements.json.gz", "wt") as f:
        json.dump({"git": commit.json(), "statements": head}, f, ensure_ascii=False)
    if args.base and args.base.exists():
        with gzip.open(args.base, "rt") as f:
            diff = changes(json.load(f), head)
        (args.out / "changes.json").write_text(json.dumps(diff, ensure_ascii=False))
    print(f"{len(pages)} pages, {len(head)} statements")


if __name__ == "__main__":
    main()
