"""Check that every C export which reads a fork name rejects the forks whose rules it lacks."""

import re
import sys
from dataclasses import dataclass
from pathlib import Path

from soundness_facts import strip_lean

ROOT = Path(__file__).resolve().parent.parent


# The module that defines the two readers of a fork name.
READERS = Path("EthLib/Base/Exports.lean")
ALLOWLIST = Path("scripts/check_fork_cap_allowlist.txt")

CAPPED = re.compile(r"\bforkUpTo\b")
UNCAPPED = re.compile(r"\bforkOfName\b|\bFork\.ofName\?")
DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|public)\s+)*"
    r"(?:def|abbrev|theorem|instance|opaque)\b\s*([^\s(:{\[]*)",
    re.M,
)
ATTRIBUTE = re.compile(r"^@\[([^\]]*)\]", re.M)
BLOCK_END = re.compile(r"^(?:end|namespace|section|open|variable|@\[)\b", re.M)
IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_'!?]*(?:\.[A-Za-z_][A-Za-z0-9_'!?]*)*")
BINDER = re.compile(r"[({]([^(){}:]*):")
SCOPE = re.compile(
    r"^(?:@\[expose\]\s+)?(?:(?:public|noncomputable|meta)\s+)*"
    r"(namespace|section|mutual|end)\b(?:[ \t]+(\S+))?",
    re.M,
)


@dataclass
class Decl:
    """A top-level Lean definition and the scope in which it appears."""

    path: str
    order: int
    namespace: str
    full_name: str
    arguments: set[str]
    body: str
    export: bool
    protected: bool

    @property
    def name(self) -> str:
        """The short name used in diagnostics and the allowlist."""
        return self.full_name.rsplit(".", 1)[-1]


def declarations(path: str, text: str) -> list[Decl]:
    """The top-level definitions of a Lean file in source order."""
    code = strip_lean(text)
    starts = list(DECL.finditer(code))
    found = []
    scopes = []
    mutual_start = None
    previous = 0
    for index, match in enumerate(starts):
        # A dotted namespace opens one scope per component.
        # Sections and mutual blocks have an end too, but add no part to the name.
        for kind, name in SCOPE.findall(code, previous, match.start()):
            parts = name.split(".")
            if kind == "end":
                del scopes[-len(parts) :]
                mutual_start = None
            else:
                scopes.extend(part if kind == "namespace" else "" for part in parts)
                if kind == "mutual":
                    mutual_start = index
        previous = match.end()
        stop = starts[index + 1].start() if index + 1 < len(starts) else len(code)
        if end := BLOCK_END.search(code, match.end(), stop):
            stop = end.start()
        attributes = " ".join(ATTRIBUTE.findall(code[match.start() : match.end()]))
        body = code[match.end() : stop]
        header = re.split(r":=|\bwhere\b", body, maxsplit=1)[0]
        arguments = {arg for names in BINDER.findall(header) for arg in names.split()}
        namespace = ".".join(filter(None, scopes))
        name = match.group(1)
        if name.startswith("_root_."):
            # A root declaration keeps the enclosing namespace for its body.
            name = name.removeprefix("_root_.")
        elif name:
            if namespace:
                name = f"{namespace}.{name}"
            namespace = name.rpartition(".")[0]
        export = re.search(r"\bexport\b", attributes) is not None
        protected = re.search(r"\bprotected\b", code[match.start() : match.end()]) is not None
        # The definitions in a mutual block can refer to each other in either order.
        order = index if mutual_start is None else mutual_start
        found.append(Decl(path, order, namespace, name, arguments, body, export, protected))
    return found


def takes_fork(decl: Decl) -> bool:
    """Whether a binder of the declaration names a fork."""
    return any("fork" in name.lower() for name in decl.arguments)


def read_allowlist(path: Path) -> tuple[dict[tuple[str, str], str], list[str]]:
    """The allowlisted definitions, each with its reason, and the malformed lines."""
    entries, problems = {}, []
    if not path.exists():
        return entries, problems
    for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if not line.strip() or line.startswith("#"):
            continue
        match = re.fullmatch(r"(\S+)\s+(\S+):\s*(.*\S)?\s*", line)
        if not match or not match.group(3):
            problems.append(f"{path}:{number}: an entry is `path name: reason`, on one line")
            continue
        entries[(match.group(1), match.group(2))] = match.group(3)
    return entries, problems


def check(root: Path) -> list[str]:
    """Every problem with the fork caps of the exports and with the allowlist."""
    allowed, problems = read_allowlist(root / ALLOWLIST)
    decls = []
    for file in sorted((root / "EthLib").rglob("*.lean")):
        relative = file.relative_to(root)
        if relative == READERS or "Proofs" in relative.parts:
            continue
        decls += declarations(relative.as_posix(), file.read_text(encoding="utf-8"))
    by_short_name: dict[str, list[Decl]] = {}
    for decl in decls:
        by_short_name.setdefault(decl.name, []).append(decl)
    used = set()
    for decl in decls:
        if UNCAPPED.search(decl.body):
            key = (decl.path, decl.name)
            if key in allowed:
                used.add(key)
            else:
                problems.append(
                    f"{decl.path}: {decl.name} reads a fork name without a cap; "
                    "use forkUpTo, or list it in the allowlist with a reason"
                )

    def helpers(caller: Decl, ident: str) -> list[Decl]:
        """The definitions that a name written in the body of the caller can refer to."""
        # Every scanned file counts, whether or not the caller imports it.
        candidates = [
            d
            for d in by_short_name.get(ident.rpartition(".")[2], [])
            if d.path != caller.path or d.order <= caller.order
        ]
        if not candidates:
            return []
        if ident.startswith("_root_."):
            return [d for d in candidates if d.full_name == ident.removeprefix("_root_.")]
        # An argument hides every definition with its name.
        receiver, dot, _ = ident.partition(".")
        if receiver in caller.arguments:
            # Field notation on an argument gives no namespace to search.
            return candidates if dot else []
        # Search the enclosing namespaces from the innermost one out.
        # A protected definition is not found by its last part alone.
        namespace = caller.namespace
        while namespace:
            full_name = f"{namespace}.{ident}"
            if found := [
                d
                for d in candidates
                if d.full_name == full_name and not (d.protected and "." not in ident)
            ]:
                return found
            namespace = namespace.rpartition(".")[0]
        if found := [d for d in candidates if d.full_name == ident]:
            return found
        # The checker does not read `open`, so any full name that ends with the written name counts.
        if found := [d for d in candidates if d.full_name.endswith("." + ident)]:
            return found
        # No definition has the written name.
        # A lowercase first part can name a local value, whose type is unknown here.
        # So every definition with the last part counts.
        # A capitalized first part names a namespace outside the scanned files.
        return candidates if receiver[:1].islower() else []

    def capped(start: Decl) -> bool:
        seen, todo = set(), [start]
        while todo:
            decl = todo.pop()
            if id(decl) in seen:
                continue
            seen.add(id(decl))
            if CAPPED.search(decl.body) or (decl.path, decl.name) in allowed:
                return True
            for ident in IDENT.findall(decl.body):
                todo += helpers(decl, ident)
        return False

    for decl in decls:
        if decl.export and takes_fork(decl) and not capped(decl):
            problems.append(
                f"{decl.path}: export {decl.name} takes a fork but never caps it with forkUpTo"
            )
    for path, name in sorted(set(allowed) - used):
        problems.append(f"{ALLOWLIST}: {path} {name} reads no fork name; remove the entry")
    return problems


def main() -> int:
    """Print each problem that the check finds, and return the exit code."""
    problems = check(ROOT)
    for problem in problems:
        print(problem, file=sys.stderr)
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
