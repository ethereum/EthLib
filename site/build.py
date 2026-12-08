"""Render the modules that `site/extract/Extract.lean` extracted into one static page each."""

import html
import json
import os
import re
import subprocess
from dataclasses import dataclass
from pathlib import Path
from typing import Any

type Json = dict[str, Any]

SITE = Path(__file__).resolve().parent
ROOT = SITE.parent
DATA = SITE / ".build" / "data"
DIST = SITE / ".build" / "dist"
REPO = "ethereum/EthLib"

# The kinds of declaration that a page shows as specification.
SPEC_KINDS = {"def", "inductive", "opaque", "instance"}
# The kinds that a theorem can be about; a statement mentions an instance only through notation.
SUBJECT_KINDS = {"def", "inductive", "opaque"}
REFERENCE_LINK = re.compile(r"\[([^\]]+)\]\[[^\]]*\]")


def git(*args: str) -> str:
    """Run git in the repository and return its output."""
    done = subprocess.run(["git", *args], cwd=ROOT, check=True, capture_output=True, text=True)
    return done.stdout.strip()


def is_proof_module(name: str) -> bool:
    """Whether a module holds proofs rather than specification."""
    return ".Proofs." in name or name.endswith(".Proofs")


def module_doc(source: str) -> str:
    """The module doc comment `/-! ... -/` of a source, without its heading line."""
    found = re.search(r"/-!(.*?)-/", source, re.S)
    if not found:
        return ""
    lines = found.group(1).strip().split("\n")
    return "\n".join(lines[1:] if lines[0].startswith("#") else lines).strip()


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
    """The index where a statement ends: its `:=`, outside brackets and comments."""
    depth = 0
    while i < stop:
        if text.startswith("--", i):
            newline = text.find("\n", i)
            i = stop if newline < 0 else newline
            continue
        if text.startswith("/-", i):
            close = text.find("-/", i)
            i = stop if close < 0 else close + 2
            continue
        if text[i] in "([{⟨":
            depth += 1
        elif text[i] in ")]}⟩":
            depth -= 1
        elif depth == 0 and any(text.startswith(end, i) for end in (":=", "\n  |", " where")):
            return i
        i += 1
    return stop


@dataclass(frozen=True)
class Reference:
    """One reference of a `.ilean` file on one line, with 0-based positions."""

    line: int
    start: int
    end: int
    # None for a local variable.
    const: str | None


class Module:
    """One extracted module: its source, its declarations and its references."""

    def __init__(self, data: Json) -> None:
        """Read the JSON that the extractor wrote for one module."""
        self.name: str = data["module"]
        self.path: str = data["path"]
        self.source: str = data["source"]
        self.lines = self.source.split("\n")
        self.symbols: dict[str, Json] = data["symbols"]
        self.ranges: dict[str, list[int]] = data["ilean"]["decls"]
        self.decls: dict[str, Json] = {d["name"]: d for d in data["decls"] if d}
        self.refs: list[Reference] = []
        for key, entry in data["ilean"]["references"].items():
            ident = json.loads(key)
            const = ident["c"]["n"] if "c" in ident else None
            spots = ([entry["definition"]] if entry.get("definition") else []) + entry["usages"]
            self.refs += [Reference(s[0], s[1], s[3], const) for s in spots if s[0] == s[2]]
        self.refs.sort(key=lambda r: (r.line, r.start))

    def offset(self, line: int, col: int) -> int:
        """The index in the source of a 0-based position."""
        return sum(len(text) + 1 for text in self.lines[:line]) + col

    def position(self, offset: int) -> tuple[int, int]:
        """The 0-based position of an index in the source."""
        before = self.source[:offset]
        return before.count("\n"), offset - (before.rfind("\n") + 1)

    def snippet(self, name: str, statement_only: bool) -> Json:
        """The source of a declaration without its doc comment, with the references inside it."""
        r = self.ranges[name]
        start = skip_doc(self.source, self.offset(r[0], r[1]))
        stop = self.offset(r[2], r[3])
        if statement_only:
            stop = statement_end(self.source, start, stop)
        text = self.source[start:stop].rstrip()
        (l0, c0), (l1, c1) = self.position(start), self.position(start + len(text))
        lines = []
        for line in range(l0, l1 + 1):
            a = c0 if line == l0 else 0
            b = c1 if line == l1 else len(self.lines[line])
            lines.append({"n": line + 1, "from": a, "text": self.lines[line][a:b]})
        inside = [ref for ref in self.refs if (l0, c0) <= (ref.line, ref.start)]
        spans = [
            {"l": ref.line + 1, "s": ref.start, "e": ref.end, "c": ref.const}
            for ref in inside
            if (ref.line, ref.end) <= (l1, c1)
        ]
        # Every constant that the whole declaration names, its proof included.
        uses = sorted({ref.const for ref in self.refs if ref.const and r[0] <= ref.line <= r[2]})
        return {"lines": lines, "spans": spans, "uses": uses, "from": r[0] + 1, "to": r[2] + 1}


@dataclass(frozen=True)
class Commit:
    """The commit that a build shows, and where its files are on GitHub."""

    sha: str
    branch: str
    date: str
    subject: str
    dirty: list[str]

    def blob(self, path: str, first: int | None = None, last: int | None = None) -> str:
        """A link to a file, or to some of its lines, at this commit."""
        lines = f"#L{first}-L{last}" if first is not None else ""
        return f"https://github.com/{REPO}/blob/{self.sha}/{path}{lines}"

    def json(self) -> Json:
        """What the page shows about the commit."""
        return {
            "repo": REPO,
            "sha": self.sha,
            "branch": self.branch,
            "date": self.date,
            "subject": self.subject,
            "dirty": self.dirty,
        }


def read_commit(modules: list[Module]) -> Commit:
    """The commit of the checkout; CI names the commit and the branch, which it checks out apart."""
    branch = os.environ.get("SITE_BRANCH") or git("rev-parse", "--abbrev-ref", "HEAD")
    return Commit(
        sha=os.environ.get("SITE_SHA") or git("rev-parse", "HEAD"),
        branch="" if branch == "HEAD" else branch,
        date=git("log", "-1", "--format=%cI"),
        subject=git("log", "-1", "--format=%s"),
        dirty=sorted(m.path for m in modules if git("status", "--porcelain", "--", m.path)),
    )


class Library:
    """Every extracted module, with each theorem attached to the definition it is about."""

    def __init__(self, modules: list[Module]) -> None:
        """Attach each theorem to the definitions that its statement mentions."""
        self.modules = {m.name: m for m in modules}
        self.symbols: dict[str, Json] = {}
        self.home: dict[str, str] = {}
        for m in modules:
            self.symbols.update(m.symbols)
            self.home.update(dict.fromkeys(m.decls, m.name))
        self.spec_modules = sorted(n for n in self.modules if not is_proof_module(n))
        self.subjects = {
            name
            for n in self.spec_modules
            for name, d in self.modules[n].decls.items()
            if d["kind"] in SUBJECT_KINDS
        }
        self.about: dict[str, list[tuple[str, Module]]] = {}
        # A theorem about no definition goes to the spec module that its module mirrors.
        # With no such spec module, it goes to a page of its own module.
        self.facts: dict[str, list[tuple[str, Module]]] = {}
        self.also: dict[str, list[str]] = {}
        for m in modules:
            for name, d in m.decls.items():
                if d["kind"] == "theorem":
                    self.attach(name, d, m)

    def attach(self, name: str, decl: Json, m: Module) -> None:
        """Attach one theorem to its main definition, or to the facts of a page."""
        mentioned = [c for c in dict.fromkeys(decl["typeConsts"]) if c in self.subjects]
        # A definition is a better subject than the type that its statement also mentions.
        defs = [c for c in mentioned if self.decl(c)["kind"] != "inductive"]
        mentioned = defs or mentioned
        if not mentioned:
            mirror = m.name.replace(".Proofs", "")
            page = mirror if mirror in self.spec_modules else m.name
            self.facts.setdefault(page, []).append((name, m))
            return
        short = name.rsplit(".", 1)[-1]
        named = [c for c in mentioned if short.startswith(c.rsplit(".", 1)[-1] + "_")]
        primary = (named or mentioned)[0]
        self.about.setdefault(primary, []).append((name, m))
        self.also[name] = [c for c in mentioned if c != primary]

    def decl(self, name: str) -> Json:
        """The extracted declaration of a name."""
        return self.modules[self.home[name]].decls[name]

    def pages(self) -> list[str]:
        """Every spec module, and every proof module that keeps theorems of its own."""
        own = [n for n in self.facts if n not in self.spec_modules]
        return sorted(n for n in self.spec_modules + own if self.has_content(n))

    def has_content(self, name: str) -> bool:
        """Whether a module has anything to show; a root that only imports has not."""
        kinds = {d["kind"] for d in self.modules[name].decls.values()}
        return bool(kinds & SPEC_KINDS) or name in self.facts

    def where(self) -> dict[str, str]:
        """The page that shows each declaration, for the links between pages."""
        out: dict[str, str] = {}
        for page in self.pages():
            for name, d in self.modules[page].decls.items():
                if d["kind"] in SPEC_KINDS and page in self.spec_modules:
                    out[name] = page
                    out.update(dict.fromkeys((t for t, _ in self.about.get(name, [])), page))
            out.update(dict.fromkeys((t for t, _ in self.facts.get(page, [])), page))
        return out


def theorem_item(lib: Library, commit: Commit, name: str, m: Module) -> Json:
    """A theorem as its card shows it: the statement only, and a link to the proof."""
    d = m.decls[name]
    full = m.snippet(name, statement_only=False)
    # The EthLib theorems that the proof names, as the `.ilean` references record them.
    relies = [
        c
        for c in full["uses"]
        if c != name and c.startswith("EthLib.") and lib.symbols.get(c, {}).get("kind") == "theorem"
    ]
    return {
        "name": name,
        "kind": "theorem",
        "doc": d["doc"],
        "axioms": d["axioms"],
        "code": m.snippet(name, statement_only=True),
        "relies": relies,
        "also": lib.also.get(name, []),
        "module": m.name,
        "proofLink": commit.blob(m.path, full["from"], full["to"]),
        "proofLines": full["to"] - full["from"] + 1,
    }


def by_position(theorems: list[tuple[str, Module]]) -> list[tuple[str, Module]]:
    """Theorems in the order of their modules, then of their lines."""
    return sorted(theorems, key=lambda t: (t[1].name, t[1].ranges[t[0]][0]))


def page_data(lib: Library, commit: Commit, name: str) -> Json:
    """Everything that the page of one module shows."""
    m = lib.modules[name]
    is_spec = name in lib.spec_modules
    order = sorted(m.decls, key=lambda n: m.ranges[n][:2])
    items: list[Json] = []
    for decl in order if is_spec else []:
        d = m.decls[decl]
        if d["kind"] not in SPEC_KINDS:
            continue
        code = m.snippet(decl, statement_only=False)
        ctors = [
            {"name": c, "doc": m.decls[c]["doc"]}
            for c in order
            if m.decls[c]["kind"] == "constructor" and c.startswith(decl + ".")
        ]
        theorems = by_position(lib.about.get(decl, []))
        items.append(
            {
                "name": decl,
                "kind": d["kind"],
                "doc": d["doc"],
                "axioms": d["axioms"],
                "code": code,
                "ctors": ctors,
                "link": commit.blob(m.path, code["from"], code["to"]),
                "theorems": [theorem_item(lib, commit, t, tm) for t, tm in theorems],
            }
        )
    facts = [theorem_item(lib, commit, t, tm) for t, tm in by_position(lib.facts.get(name, []))]
    theorems: list[Json] = [t for i in items for t in i["theorems"]] + facts
    proof_modules = sorted({t["module"] for t in theorems} - {name})
    # Only the symbols that the code of this page refers to.
    codes = [i["code"] for i in items] + [t["code"] for t in theorems]
    used = {s["c"] for code in codes for s in code["spans"] if s["c"]}
    used |= {r for t in theorems for r in t["relies"]}
    return {
        "mode": "module",
        "module": name,
        "path": m.path,
        "doc": module_doc(m.source),
        "items": items,
        "facts": facts,
        "proofOnly": not is_spec,
        "proofModules": [
            {
                "name": p,
                "path": lib.modules[p].path,
                "doc": module_doc(lib.modules[p].source),
                "link": commit.blob(lib.modules[p].path),
            }
            for p in proof_modules
        ],
        "specLink": commit.blob(m.path),
        "git": commit.json(),
        "symbols": {k: lib.symbols[k] for k in sorted(used) if lib.symbols.get(k)},
    }


def summary(page: Json) -> Json:
    """What the index and the module menu show of a page."""
    theorems = [t for i in page["items"] for t in i["theorems"]] + page["facts"]
    title = page["doc"].split("\n\n")[0].replace("\n", " ")
    return {
        "name": page["module"],
        "title": REFERENCE_LINK.sub(r"\1", title),
        "proofOnly": page["proofOnly"],
        "defs": sum(1 for i in page["items"] if i["kind"] in {"def", "opaque"}),
        "types": sum(1 for i in page["items"] if i["kind"] == "inductive"),
        "theorems": len(theorems),
        "sorry": sum(1 for t in theorems if "sorryAx" in t["axioms"]),
    }


def write_page(path: Path, title: str, data: Json) -> None:
    """Write one page, with its style, its data and its script inline."""
    template = (SITE / "src" / "index.html").read_text()
    # `</` would end the inline script early.
    payload = json.dumps(data, ensure_ascii=False).replace("</", "<\\/")
    path.write_text(
        template.replace("/*TITLE*/", html.escape(title))
        .replace("/*STYLE*/", (SITE / "src" / "style.css").read_text())
        .replace("/*DATA*/", f"window.ETHLIB = {payload};")
        .replace("/*APP*/", (SITE / "src" / "app.js").read_text())
    )


def main() -> None:
    """Render every extracted module, and an index of them."""
    modules = [Module(json.loads(p.read_text())) for p in sorted(DATA.glob("*.json"))]
    lib = Library(modules)
    commit = read_commit(modules)
    where = lib.where()
    pages = [page_data(lib, commit, name) for name in lib.pages()]
    nav = [summary(page) for page in pages]
    DIST.mkdir(parents=True, exist_ok=True)
    for page in pages:
        data = page | {"where": where, "nav": nav}
        write_page(DIST / f"{page['module']}.html", page["module"], data)
    write_page(DIST / "index.html", "EthLib", {"mode": "index", "nav": nav, "git": commit.json()})
    print(f"{len(pages)} pages in {DIST}")


if __name__ == "__main__":
    main()
