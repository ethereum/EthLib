"""Check the import rules of ARCHITECTURE.md on the header of every Lean module under `EthLib/`."""

import importlib.util
import re
import sys
import tomllib
from collections import Counter, deque
from collections.abc import Iterable, Mapping, Sequence, Set as AbstractSet
from functools import cache
from pathlib import Path
from typing import NamedTuple

ROOT = Path(__file__).resolve().parent.parent

# Load the comment stripper of `soundness_facts.py` by path: `scripts` is not a package.
_spec = importlib.util.spec_from_file_location(
    "soundness_facts", Path(__file__).resolve().parent / "soundness_facts.py"
)
assert _spec and _spec.loader
_facts = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_facts)
strip_lean = _facts.strip_lean

# The layers of ARCHITECTURE.md "Layers", by rank. Execution and Consensus share a rank.
LAYERS = {
    "Base": 0,
    "Cryptography": 1,
    "Serialization": 2,
    "Networking": 3,
    "Execution": 4,
    "Consensus": 4,
    "Engine": 5,
}
# The aggregators import every layer, so the layer order does not apply to them.
AGGREGATORS = {"EthLib", "EthLib.Proofs", "EthLib.Exports"}
# The packages of the Lean toolchain, which a specification and a C export may import.
TOOLCHAIN = {"Init", "Std", "Lean"}
# The only modules that may `import all` a module outside EthLib, as BUILDING.md states.
TOOLCHAIN_HOME = ("EthLib", "Base", "Proofs", "Toolchain")
# The first tier of Cryptography: hashes and Merkle trees, which import no other part of it.
FIRST_TIER = ("Hash", "Merkle")
# The two hash-based signatures, whose modules never reach each other through their imports.
SCHEMES = ("Xmss", "Sphincs")
KIND_NAMES = {"specification": "a specification", "property": "a property", "export": "a C export"}
# The models and the refinement modules of ARCHITECTURE.md "Three kinds of content".
KINDS = "coverage/kinds.toml"
# The imports that break a rule on purpose, each listed with the rule it breaks.
BASELINE = "scripts/check_layers_baseline.txt"
# The rules that an entry of the baseline file can allow, each by its label.
BASELINE_RULES = {
    "layer": "the rules of layers and kinds of module",
    "import-all": "the rule of `import all`",
    "cycle": "the rule of directory cycles",
    "model": "the rule of models",
}

HEADER_WORD = re.compile(r"\s*(module|prelude)\b")
IMPORT = re.compile(r"\s*(?:public\s+)?(meta\s+)?import\s+(all\s+)?((?:«[^»]*»|[^\s«])+)")
MODULE_COMPONENT = re.compile(r"«[^»]*»|[^.]+")
LIBRARY = re.compile(r"^lean_lib\s+«?([A-Za-z0-9_]+)»?\s+where(.*?)(?=^\S|\Z)", re.M | re.S)
ROOTS = re.compile(r"roots\s*:=\s*#\[(.*?)\]", re.S)
LAYER_ROW = re.compile(r"^\|\s*([A-Za-z]+)\s*\|.*\|\s*`EthLib/([A-Za-z]+)/`\s*\|\s*$", re.M)


class Import(NamedTuple):
    """One import line of a module header."""

    module: str
    meta: bool
    line: int
    all: bool = False


def read_header(text: str) -> tuple[list[Import], str]:
    """The imports of a Lean file, read from its header, and the code after the header."""
    code = strip_lean(text)
    found, index = [], 0
    while True:
        if word := HEADER_WORD.match(code, index):
            index = word.end()
        elif match := IMPORT.match(code, index):
            module = join_module(module_parts(match.group(3)))
            # `strip_lean` keeps every newline, so the line number is the one in the file.
            line = code.count("\n", 0, match.start(3)) + 1
            found.append(Import(module, bool(match.group(1)), line, bool(match.group(2))))
            index = match.end()
        else:
            return found, code[index:]


def header_imports(text: str) -> list[Import]:
    """The imports of a Lean file, read from its header."""
    return read_header(text)[0]


def imports(text: str) -> list[str]:
    """The modules that a Lean file imports, read from its header."""
    return [found.module for found in header_imports(text)]


def meta_problems(
    headers: dict[str, list[Import]], graph: dict[str, list[str]]
) -> list[tuple[str, Import, str]]:
    """
    Each `meta import` that could let an export run specification code while it is elaborated.

    Each problem is the module that writes the import, the import, and the rule it breaks.

    Under the module system, a module runs imported code at elaboration only through `meta import`.
    But an `elab` defined in another module runs while the module that uses it is elaborated.
    So the check walks every module that an export reaches through its imports, of any kind.
    A `meta import` also makes the code of every module that the imported one reaches runnable.
    So no module on that walk meta-imports a module that reaches a specification.

    A specification never uses `meta import`, whether an export reaches it or not.
    An `elab` or a `meta def` written in a specification with no `meta import` is not seen here.

    A specification whose own imports are all in the toolchain does not count as reached.
    It can run no other specification code, so a shared primitive such as the hex reader
    can serve both the specification and the conversion core of the exports.
    """
    reaches: dict[str, bool] = {}

    def toolchain_only(module: str) -> bool:
        return all(module_parts(found.module)[0] in TOOLCHAIN for found in headers.get(module, []))

    def reaches_specification(module: str) -> bool:
        if module not in reaches:
            # Lean rejects a cycle of imports; the mark only keeps a broken tree from looping.
            reaches[module] = False
            reaches[module] = module in graph and (
                (kind(module) == "specification" and not toolchain_only(module))
                or any(reaches_specification(imported) for imported in graph[module])
            )
        return reaches[module]

    # Walk breadth first, and remember an export that reaches each module.
    exports = [name for name in sorted(graph) if "Exports" in module_parts(name)]
    reached = {name: name for name in exports}
    queue = deque(exports)
    while queue:
        current = queue.popleft()
        for imported in graph[current]:
            if imported in graph and imported not in reached:
                reached[imported] = reached[current]
                queue.append(imported)

    problems = []
    for name in sorted(headers):
        for found in headers[name]:
            if not found.meta:
                continue
            if kind(name) == "specification":
                problems.append((name, found, "a specification never uses `meta import`"))
            elif name in reached and reaches_specification(found.module):
                via = "" if reached[name] == name else f"{reached[name]} reaches it, and "
                rule = f"{via}no export runs specification code while it is elaborated"
                problems.append((name, found, rule))
    return problems


def module_parts(module: str) -> list[str]:
    """The name components, keeping a dot inside a quoted identifier inside its component."""
    return [
        part[1:-1] if part.startswith("«") else part for part in MODULE_COMPONENT.findall(module)
    ]


def join_module(parts: Sequence[str]) -> str:
    """Join name components without treating a literal dot as a directory separator."""
    return ".".join(
        f"«{part}»" if "." in part or any(char.isspace() for char in part) else part
        for part in parts
    )


def module_name(path: Path, root: Path) -> str:
    """The Lean module name of a file under `root`."""
    return join_module(path.relative_to(root).with_suffix("").parts)


def kind(module: str) -> str:
    """The kind of a module: a property, an export or a specification."""
    parts = module_parts(module)
    if "Proofs" in parts:
        return "property"
    if "Exports" in parts:
        return "export"
    return "specification"


def layer(module: str) -> str | None:
    """The layer of an `EthLib` module, or None outside the layers."""
    parts = module_parts(module)
    return parts[1] if len(parts) > 1 and parts[0] == "EthLib" and parts[1] in LAYERS else None


def first_tier(module: str) -> bool:
    """Whether a module sits in the first tier of Cryptography."""
    parts = module_parts(module)
    return parts[:2] == ["EthLib", "Cryptography"] and len(parts) > 2 and parts[2] in FIRST_TIER


def scheme(module: str) -> str | None:
    """The hash-based signature whose tree holds a module, if exactly one does."""
    found = [name for name in SCHEMES if name in module_parts(module)]
    return found[0] if len(found) == 1 else None


def scheme_problems(graph: dict[str, list[str]]) -> list[tuple[str, str, str]]:
    """Each module of one scheme that reaches the other: the module, its import, the target."""
    problems = []
    for name in sorted(graph):
        own = scheme(name)
        if own is None:
            continue
        # Search breadth first, and remember the import of `name` that each module comes from.
        first = {imported: imported for imported in graph[name] if imported in graph}
        queue = deque(first)
        while queue:
            current = queue.popleft()
            other = scheme(current)
            if other is not None and other != own:
                problems.append((name, first[current], current))
                break
            for imported in graph[current]:
                if imported in graph and imported not in first:
                    first[imported] = first[current]
                    queue.append(imported)
    return problems


def directory_cycles(
    graph: Mapping[str, Sequence[str]],
    directory_roots: AbstractSet[str],
) -> list[tuple[str, str, tuple[str, ...]]]:
    """
    Each import in a directory cycle, with one closed path of directories.

    `directory_roots` names root modules whose directories exist, even without Lean files.
    Directory edges include every module reached through an import, at any depth.
    """
    directories = set(directory_roots) | {
        join_module(parts[:size])
        for name in graph
        if layer(name) is not None
        for parts in [module_parts(name)]
        for size in range(2, len(parts))
    }

    @cache
    def containers(name: str) -> list[str]:
        # A root such as `BuilderApi.lean` belongs to `BuilderApi/`, when that directory exists.
        parts = module_parts(name)
        if name not in directories:
            parts = parts[:-1]
        return [join_module(parts[:size]) for size in range(3, len(parts) + 1)]

    reached: dict[str, set[str]] = {}
    module_layers = {name: layer(name) for name in graph}

    def reachable(name: str) -> set[str]:
        # Visit descendants before their importer without using Python's recursion stack.
        stack = [(name, False)]
        while stack:
            current, expanded = stack.pop()
            if expanded:
                for imported in graph[current]:
                    if imported in graph:
                        reached[current].update(reached[imported])
            elif current not in reached:
                # Lean rejects module cycles; the mark keeps a broken tree from looping.
                reached[current] = {imported for imported in graph[current] if imported in graph}
                stack.append((current, True))
                stack.extend(
                    (imported, False) for imported in sorted(reached[current], reverse=True)
                )
        return reached[name]

    @cache
    def targets(name: str, source_layer: str) -> set[str]:
        return {
            target
            for module in {name} | reachable(name)
            if module_layers[module] == source_layer
            for target in containers(module)
        }

    edges: dict[tuple[str, str], list[tuple[str, str]]] = {}
    directory_graph: dict[str, set[str]] = {}
    for name in sorted(graph):
        source_layer = module_layers[name]
        if source_layer is None:
            continue
        for imported in sorted(set(graph[name])):
            if imported not in graph:
                continue
            pairs = []
            for source in containers(name):
                # An import inside `source` adds no pair; the line that leaves `source` reports it.
                if source in containers(imported):
                    continue
                for target in sorted(targets(imported, source_layer)):
                    if (
                        source == target
                        or source.startswith(target + ".")
                        or target.startswith(source + ".")
                    ):
                        continue
                    # Project onto ancestors too: `Evm/Call/` can depend on all of `Blocks/`.
                    pairs.append((source, target))
                    directory_graph.setdefault(source, set()).add(target)
                    directory_graph.setdefault(target, set())
            if pairs:
                edges[name, imported] = pairs

    # Cache a breadth-first search from each target, including the predecessor for a witness.
    searches: dict[str, dict[str, str | None]] = {}

    def predecessors(start: str) -> dict[str, str | None]:
        if start not in searches:
            found: dict[str, str | None] = {start: None}
            queue = deque([start])
            while queue:
                current = queue.popleft()
                for target in sorted(directory_graph[current]):
                    if target not in found:
                        found[target] = current
                        queue.append(target)
            searches[start] = found
        return searches[start]

    problems = []
    for (name, imported), pairs in edges.items():
        for source, target in pairs:
            previous = predecessors(target)
            if source not in previous:
                continue
            path = []
            current: str | None = source
            while current is not None:
                path.append(current)
                current = previous[current]
            problems.append((name, imported, (source, *reversed(path))))
            break
    return problems


def external_reached(graph: dict[str, list[str]]) -> dict[str, str]:
    """
    The first module outside EthLib and the toolchain that each property reaches, if any.

    The search passes only through properties.
    A specification or an export on the way reports its own imports.
    So an import that breaks the rule is reported once, where it is written.
    """
    found: dict[str, str | None] = {}

    def visit(name: str) -> str | None:
        if name in found:
            return found[name]
        # Lean rejects a cycle of imports; the mark only keeps a broken tree from looping.
        found[name] = None
        for imported in graph[name]:
            package = module_parts(imported)[0]
            if package != "EthLib":
                reached = None if package in TOOLCHAIN else imported
            elif imported in graph and kind(imported) == "property":
                reached = visit(imported)
            else:
                reached = None
            if reached is not None:
                found[name] = reached
                break
        return found[name]

    for name in sorted(graph):
        if kind(name) == "property":
            visit(name)
    return {name: reached for name, reached in found.items() if reached is not None}


def reach_problems(graph: dict[str, list[str]]) -> list[tuple[str, str, str]]:
    """
    Each import of a property through which a C export reaches another library.

    Each problem is the export, the property it imports, and the module outside that it reaches.
    An export that imports an outside module itself breaks another rule, so it is not reported here.
    """
    reached = external_reached(graph)
    problems = []
    for name in sorted(graph):
        if kind(name) != "export":
            continue
        for imported in graph[name]:
            if imported in reached and kind(imported) == "property":
                problems.append((name, imported, reached[imported]))
    return problems


def toolchain_home(module: str) -> bool:
    """Whether a module sits in the directory of the modules that read toolchain bodies."""
    parts = module_parts(module)
    return (
        len(parts) > len(TOOLCHAIN_HOME) and tuple(parts[: len(TOOLCHAIN_HOME)]) == TOOLCHAIN_HOME
    )


def import_all_problems(headers: dict[str, list[Import]]) -> list[tuple[str, Import, str]]:
    """
    Each `import all` of a module outside EthLib that the rule of BUILDING.md does not allow.

    Each problem is the module that writes the import, the import, and the rule it breaks.

    Such an import reads private declarations and bodies, which a new version can change.
    So only a module under `EthLib/Base/Proofs/Toolchain/` writes it, and states public theorems.
    Each outside module has one such module, so a change to it breaks one file.
    """
    homes: dict[str, list[str]] = {}
    problems = []
    for name in sorted(headers):
        for found in headers[name]:
            if not found.all or module_parts(found.module)[0] == "EthLib":
                continue
            if toolchain_home(name):
                homes.setdefault(found.module, []).append(name)
            else:
                home = "/".join(TOOLCHAIN_HOME)
                problems.append((name, found, f"only a module under {home}/ reads its bodies"))
    for imported, names in sorted(homes.items()):
        for name in names[1:]:
            found = next(item for item in headers[name] if item.all and item.module == imported)
            problems.append((name, found, f"{names[0]} already reads its bodies"))
    return problems


def library_roots(lakefile: str) -> list[str]:
    """The root modules of each `lean_lib` of the lakefile; without `roots`, the library itself."""
    roots = []
    for name, body in LIBRARY.findall(lakefile):
        if listed := ROOTS.search(body):
            roots += re.findall(r"`([A-Za-z0-9_.]+)", listed.group(1))
        else:
            roots.append(name)
    return roots


def import_problems(module: str, imported: str) -> list[str]:
    """Why one import breaks a rule, if it does."""
    problems = []
    source, target = kind(module), kind(imported)
    package = module_parts(imported)[0]
    if package != "EthLib":
        if source != "property" and package not in TOOLCHAIN:
            problems.append(f"{KIND_NAMES[source]} imports only EthLib and the toolchain")
        return problems
    if source == "specification" and target != "specification":
        problems.append(f"a specification never imports {KIND_NAMES[target]}")
    if (
        source == "specification"
        and first_tier(module)
        and layer(imported) == "Cryptography"
        and target == "specification"
        and not first_tier(imported)
    ):
        problems.append("hashes and Merkle trees import no other part of Cryptography")
    here, there = layer(module), layer(imported)
    if module not in AGGREGATORS and here and there and here != there:
        if LAYERS[there] > LAYERS[here]:
            problems.append(f"{here} sits below {there}")
        elif LAYERS[there] == LAYERS[here]:
            problems.append(f"{here} and {there} never import each other")
    return problems


class Kinds(NamedTuple):
    """The model prefixes and the refinement modules that the kinds file declares."""

    models: tuple[str, ...]
    refinement: tuple[str, ...]


class KindsError(ValueError):
    """The kinds file is not valid TOML, or is not two lists of distinct module names."""


def read_kinds(text: str) -> Kinds:
    """The declarations of a kinds file, or a `KindsError` that says what is wrong."""
    try:
        declared: dict[str, object] = tomllib.loads(text)
    except tomllib.TOMLDecodeError as error:
        raise KindsError(f"not valid TOML: {error}") from error
    if unknown := sorted(set(declared) - set(Kinds._fields)):
        raise KindsError(f"unknown keys {unknown}; the file holds only {list(Kinds._fields)}")

    def names(key: str) -> tuple[str, ...]:
        if key not in declared:
            raise KindsError(f"the key {key} is missing")
        value = declared[key]
        if not isinstance(value, list):
            raise KindsError(f"{key} must be a list of module names, each a string")
        strings = tuple(name for name in value if isinstance(name, str))
        if len(strings) != len(value):
            raise KindsError(f"{key} must be a list of module names, each a string")
        if duplicates := sorted(name for name, count in Counter(strings).items() if count > 1):
            raise KindsError(f"{key} lists {duplicates} more than once")
        return strings

    return Kinds(models=names("models"), refinement=names("refinement"))


def is_model(module: str, models: Iterable[str]) -> bool:
    """Whether a module is a model: a declared prefix, or a module under one."""
    return any(module == prefix or module.startswith(prefix + ".") for prefix in models)


def reaches_model(graph: Mapping[str, Sequence[str]], models: Sequence[str]) -> dict[str, bool]:
    """Whether each module is a model or reaches one through its imports."""
    reached: dict[str, bool] = {}

    def visit(name: str) -> bool:
        if name not in reached:
            # Lean rejects a cycle of imports; the mark only keeps a broken tree from looping.
            reached[name] = False
            reached[name] = is_model(name, models) or any(
                visit(imported) for imported in graph[name] if imported in graph
            )
        return reached[name]

    for name in sorted(graph):
        visit(name)
    return reached


def stale_kinds(
    graph: Mapping[str, Sequence[str]], gatherers: AbstractSet[str], kinds: Kinds
) -> list[str]:
    """
    Each declaration of the kinds file that names no module, or a module of the wrong kind.

    A refinement module is checked only to reach a model: only a reviewer can see its theorems.
    """
    stale = []
    for prefix in kinds.models:
        if not any(is_model(name, [prefix]) for name in graph):
            stale.append(f"{KINDS}: no module is under the model {prefix}")
        elif kind(prefix) != "property":
            stale.append(f"{KINDS}: the model {prefix} is not under a Proofs directory")
    reached = reaches_model(graph, kinds.models)
    for name in kinds.refinement:
        if name not in graph:
            reason = "does not exist"
        elif kind(name) != "property":
            reason = "is not a property module"
        elif is_model(name, kinds.models):
            reason = "is a model"
        elif name in AGGREGATORS:
            reason = "is an aggregator"
        elif name in gatherers:
            reason = "only gathers imports"
        elif not reached[name]:
            reason = "reaches no model"
        else:
            continue
        stale.append(f"{KINDS}: the refinement module {name} {reason}")
    return stale


def model_imports(
    graph: Mapping[str, Sequence[str]], gatherers: AbstractSet[str], kinds: Kinds
) -> list[tuple[str, str]]:
    """
    Each direct import of a model by a property module that the kinds file does not allow.

    Each import is the module that writes it and the model it names.
    A module whose body holds nothing but imports gathers other modules and states nothing.
    So it is exempt, as are the aggregators and the models themselves.
    """
    exempt = gatherers | AGGREGATORS | set(kinds.refinement)
    return [
        (name, imported)
        for name in sorted(graph)
        if kind(name) == "property" and not is_model(name, kinds.models) and name not in exempt
        for imported in graph[name]
        if is_model(imported, kinds.models)
    ]


class Entry(NamedTuple):
    """One entry of the baseline file: the rule it allows, the importing and imported modules."""

    rule: str
    module: str
    imported: str

    def __str__(self) -> str:
        """The entry as a line of the baseline file."""
        return f"{self.rule} {self.module} {self.imported}"


def read_baseline(text: str) -> tuple[dict[Entry, int], list[str]]:
    """
    The entries of a baseline file, each with its line number, and a problem for each bad line.

    Each entry allows one import to break only the rule that its label names.
    """
    entries: dict[Entry, int] = {}
    problems = []
    labels = ", ".join(BASELINE_RULES)
    for number, line in enumerate(text.splitlines(), start=1):
        fields = line.split("#", 1)[0].split()
        if not fields:
            continue
        where = f"{BASELINE}:{number}"
        if len(fields) != 3 or fields[0] not in BASELINE_RULES:
            problems.append(
                f"{where}: write <rule> <module> <imported module>, "
                f"with the rule one of {labels}, not: {' '.join(fields)}"
            )
            continue
        entry = Entry(*fields)
        if entry in entries:
            problems.append(f"{where}: {entry} repeats line {entries[entry]}; remove it")
            continue
        entries[entry] = number
    return entries, problems


def check(root: Path) -> list[str]:
    """Every problem in the repository at `root`, one line each."""
    problems = []
    files = sorted((root / "EthLib").rglob("*.lean")) + sorted(root.glob("EthLib.lean"))
    modules = {module_name(path, root): path for path in files}
    parsed = {name: read_header(path.read_text(encoding="utf-8")) for name, path in modules.items()}
    headers = {name: lines for name, (lines, _) in parsed.items()}
    graph = {name: [found.module for found in lines] for name, lines in headers.items()}
    gatherers = {name for name, (_, rest) in parsed.items() if not rest.strip()}

    for name, path in modules.items():
        if name not in AGGREGATORS and layer(name) is None:
            problems.append(f"{path.relative_to(root)}: not in a layer of ARCHITECTURE.md")

    baseline_path = root / BASELINE
    baseline: dict[Entry, int] = {}
    if baseline_path.exists():
        baseline, bad_lines = read_baseline(baseline_path.read_text(encoding="utf-8"))
        problems += bad_lines
    used: set[Entry] = set()

    def allowed(rule: str, name: str, imported: str) -> bool:
        """Whether the baseline allows the import to break the rule; mark the entry used if so."""
        entry = Entry(rule, name, imported)
        if entry in baseline:
            used.add(entry)
            return True
        return False

    for name, imported_list in graph.items():
        for imported in imported_list:
            found = import_problems(name, imported)
            if found and not allowed("layer", name, imported):
                for problem in found:
                    problems.append(
                        f"{modules[name].relative_to(root)}: imports {imported}, but {problem}"
                    )

    for name, found, rule in import_all_problems(headers):
        if not allowed("import-all", name, found.module):
            problems.append(
                f"{modules[name].relative_to(root)}:{found.line}: "
                f"imports all of {found.module}, but {rule}"
            )

    directory_roots = {name for name, path in modules.items() if path.with_suffix("").is_dir()}
    # A meta-imported property supplies erased proofs, not runtime dependencies of an export.
    # Lean's phase check rejects a runtime definition that uses its executable declarations.
    # The separate meta-import check still forbids reaching specification code this way.
    directory_graph = {
        name: [
            found.module
            for found in headers[name]
            if not (found.meta and kind(name) == "export" and kind(found.module) == "property")
        ]
        for name in graph
    }
    for name, imported, cycle in directory_cycles(directory_graph, directory_roots):
        if not allowed("cycle", name, imported):
            line = next(found.line for found in headers[name] if found.module == imported)
            path = " -> ".join("/".join(module_parts(directory)) + "/" for directory in cycle)
            problems.append(
                f"{modules[name].relative_to(root)}:{line}: imports {imported}, "
                f"which forms a directory cycle: {path}"
            )

    kinds_path = root / KINDS
    kinds = None
    if not kinds_path.exists():
        problems.append(f"{KINDS}: missing")
    else:
        try:
            kinds = read_kinds(kinds_path.read_text(encoding="utf-8"))
        except KindsError as error:
            problems.append(f"{KINDS}: {error}")
    if kinds is not None:
        problems += stale_kinds(graph, gatherers, kinds)
        for name, model in model_imports(graph, gatherers, kinds):
            if not allowed("model", name, model):
                problems.append(
                    f"{modules[name].relative_to(root)}: imports the model {model}, "
                    f"but {KINDS} does not declare it a refinement module"
                )
    for entry, number in sorted(baseline.items(), key=lambda item: item[1]):
        # Without the kinds file, the check cannot tell whether a model entry is still needed.
        if entry in used or (kinds is None and entry.rule == "model"):
            continue
        problems.append(
            f"{BASELINE}:{number}: {entry} no longer breaks "
            f"{BASELINE_RULES[entry.rule]}; remove the entry"
        )

    for name, found, rule in meta_problems(headers, graph):
        problems.append(
            f"{modules[name].relative_to(root)}:{found.line}: meta-imports {found.module}, "
            f"but {rule}"
        )

    for name, imported, target in scheme_problems(graph):
        via = "" if imported == target else f", which reaches {target}"
        problems.append(
            f"{modules[name].relative_to(root)}: imports {imported}{via}, "
            f"but {scheme(name)} and {scheme(target)} never import each other"
        )

    for name, imported, target in reach_problems(graph):
        problems.append(
            f"{modules[name].relative_to(root)}: imports {imported}, which reaches {target}, "
            "but a C export reaches nothing beyond EthLib and the toolchain"
        )

    roots = [
        r
        for r in library_roots((root / "lakefile.lean").read_text(encoding="utf-8"))
        if r in modules
    ]
    if not roots:
        problems.append("lakefile.lean: no library root under EthLib/ found")
    reached, stack = set(roots), list(roots)
    while stack:
        for imported in graph[stack.pop()]:
            if imported in modules and imported not in reached:
                reached.add(imported)
                stack.append(imported)
    for name in sorted(set(modules) - reached):
        problems.append(f"{modules[name].relative_to(root)}: no library root imports it")

    architecture = root / "ARCHITECTURE.md"
    if architecture.exists():
        listed = {directory for _, directory in LAYER_ROW.findall(architecture.read_text())}
        if listed != set(LAYERS):
            problems.append(
                f"ARCHITECTURE.md lists the layers {sorted(listed)}, "
                f"but this check knows {sorted(LAYERS)}"
            )
    return problems


def main() -> int:
    """Print each problem that the check finds, and return the exit code."""
    problems = check(ROOT)
    for problem in problems:
        print(problem, file=sys.stderr)
    if not problems:
        print("The imports follow the rules of ARCHITECTURE.md.")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
