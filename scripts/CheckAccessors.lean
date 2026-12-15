import Lean

/-!
# `CheckAccessors`

Lists every defaulting accessor that the specification's elaborated declarations use.

A defaulting accessor returns a value instead of failing.

It does so on an index out of range, or on an empty collection.

- `xs[i]!` and `xs.get! i` return the `Inhabited` default when the index is out of range.
- `xs.set! i v` returns `xs` unchanged when the index is out of range.
- `xs.back!` returns the `Inhabited` default on an empty collection.
- `panic! msg` always returns the `Inhabited` default.

The explicit index defaults return a value of the caller's choice instead.

- `xs.getD i d`, `xs.headD d` and `xs.getLastD d` return `d` past the end.
- `xs[i]?.getD d`, `xs.head?.getD d`, `xs.getLast?.getD d` and `xs.back?.getD d` do too.
- So does `(xs[i]?.map f).getD d`, and the same with `bind`.
- `xs.setIfInBounds i v`, `xs.set i v`, `xs.modify i f` and `xs.swapIfInBounds i j` change nothing.

The exact list in `scripts/check_accessors_baseline.txt` may only shrink.

`scripts/check_accessors_sources.txt` is the exact list of the index defaults that a source defines.

Each of its entries gives that rule.

The check does not see some ways to fall back to a default.

Each one is covered elsewhere or outside the scope of this check:

- The body of a `partial def`, which another check rejects in the specification.
- The callers of a wrapper whose name has no `!`: the wrapper is counted once, in its own body.
- An index read bound to a name before its `getD`, such as `let x := xs[i]?` then `x.getD d`.
- An index read whose `none` a `match` or `Option.elim` turns into a value.
- A default written by hand, such as `if h : i < xs.size then xs[i] else d`, and its wrappers.
- An index read of a structure with its own `GetElem?` instance, such as a rooted vector.
- The defaults of a map, such as `m.getD k d`, and of an optional value that no index reads.
-/

open Lean

namespace CheckAccessors

/-- The functions that report a failure and return the `Inhabited` default. -/
def panicFamily : NameSet :=
  .ofList [``panicCore, ``panic, ``panicWithPos, ``panicWithPosWithDecl]

/-- The explicit index defaults that are functions of their own.

Each one takes a value to return, or returns the collection unchanged, past the end. -/
def indexDefaults : NameSet :=
  .ofList [``Array.getD, ``List.getD, ``Vector.getD, ``Subarray.getD, ``List.headD,
    ``List.getLastD, ``Array.setIfInBounds, ``Vector.setIfInBounds, ``List.set, ``Array.modify,
    ``List.modify, ``Array.swapIfInBounds]

/-- The reads of an index or of an end, other than `xs[i]?`, that return `none` past the end. -/
def indexReads : NameSet :=
  .ofList [``List.head?, ``List.getLast?, ``Array.back?, ``Vector.back?]

/-- The sequences whose `xs[i]?` reads an index, as opposed to a key of a map. -/
def sequences : NameSet :=
  .ofList [``Array, ``List, ``Vector, ``ByteArray, ``Subarray, ``FloatArray]

/-- Whether the type `t` is a sequence, through the definitions that name one, such as `Bytes`. -/
def isSequence (env : Environment) : Nat → Expr → Bool
  | 0, _ => false
  | fuel + 1, t =>
    let t := t.consumeMData
    match t.getAppFn with
    | .const n us =>
      sequences.contains n ||
        match env.find? n with
        -- A definition of a type is unfolded once with the arguments it is given.
        | some (.defnInfo v) =>
          isSequence env fuel ((v.value.instantiateLevelParams v.levelParams us).beta t.getAppArgs)
        | _ => false
    | _ => false

/-- Whether `e` reads an index or an end of a sequence, and so gives `none` past the end. -/
partial def isIndexRead (env : Environment) (e : Expr) : Bool :=
  let e := e.consumeMData
  match e.getAppFn with
  | .const n _ =>
    indexReads.contains n ||
      -- `xs[i]?` is an index read when its collection, its first argument, is a sequence.
      (n == ``GetElem?.getElem? && (e.getAppArgs[0]?.any (isSequence env 8))) ||
      -- `o.map f` and `o.bind f` are `none` when `o` is, so they read what `o` reads.
      --
      -- The option of `map` comes after the two types and the function, that of `bind` before it.
      (n == ``Option.map && (e.getAppArgs[3]?.any (isIndexRead env))) ||
      (n == ``Option.bind && (e.getAppArgs[2]?.any (isIndexRead env)))
  | _ => false

/-- Whether calling `n` can return a default in place of failing. -/
def isDefaulting (env : Environment) (n : Name) : Bool :=
  -- The kernel and the compiled code give the same value.
  --
  -- Compiled code also prints a message to stderr, which nothing checks.
  --
  -- So an input that reaches one is accepted silently, in proofs and in the bindings alike.
  --
  -- The panic functions are the exception to the naming below, and they are listed by name.
  panicFamily.contains n ||
    -- The index defaults that are functions of their own are listed by name too.
    --
    -- `Option.getD` counts only on an index read, at its call: see `occurrences`.
    indexDefaults.contains n ||
    -- Lean names each other one with `!`, such as `getElem!`, `Array.set!` and `Option.get!`.
    --
    -- The deprecated `String.get` returns a default character at a bad position, with no `!`.
    --
    -- It is not in the scope of this check.
    --
    -- A wrapper whose name has no `!` is counted once, in its own body.
    --
    -- Its callers are not counted.
    ((n.components.any fun c => match c with
        | .str _ s => s.contains '!'
        | _ => false) &&
      -- A theorem about one, such as `getElem!_pos`, computes nothing, so it is no accessor.
      !(env.find? n |>.any (· matches .thmInfo _)))

/-- The binder kinds of a constant's arguments, read from its type. -/
def binderInfos (env : Environment) (f : Name) : Array BinderInfo :=
  go ((env.find? f).map (·.type) |>.getD (.sort .zero)) #[]
where
  /-- The binder kinds of the leading `∀`s of a type. -/
  go : Expr → Array BinderInfo → Array BinderInfo
    | .forallE _ _ b bi, acc => go b (acc.push bi)
    | _, acc => acc

/-- Each occurrence of a defaulting accessor in `e`, counted with multiplicity.

Only explicit arguments are searched, so an accessor only inside an implicit argument is missed. -/
partial def occurrences (env : Environment) (e : Expr) (acc : NameMap Nat) : NameMap Nat :=
  match e with
  | .const n _ => if isDefaulting env n then acc.insert n ((acc.getD n 0) + 1) else acc
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    let infos := match f with
      | .const n _ => binderInfos env n
      | _ => #[]
    let acc := occurrences env f acc
    -- `Option.getD o d` is an index default when `o`, its explicit argument, reads an index.
    --
    -- For example, `xs[i]?.getD 0` elaborates to `Option.getD xs[i]? 0`.
    let acc := match f with
      | .const n _ =>
        if n == ``Option.getD && (args[1]?.any (isIndexRead env)) then
          acc.insert n ((acc.getD n 0) + 1)
        else acc
      | _ => acc
    -- The elaborator copies a term into implicit and instance arguments.
    --
    -- Counting those would count one site several times.
    --
    -- For example, `if xs[i]! ≠ 0 then a else b` elaborates to an `ite` with `xs[i]!` twice.
    --
    -- One is the explicit condition, and the other is the instance that decides it.
    --
    -- Only the explicit occurrence is counted.
    (args.zipIdx).foldl (init := acc) fun acc (a, i) =>
      if (infos[i]?.getD .default).isExplicit then occurrences env a acc else acc
  -- A binder type of `∀` is part of a statement, as in `(h : xs[i]! = 0) → ...`.
  | .forallE _ t b _ => occurrences env b (occurrences env t acc)
  | .lam _ _ b _ => occurrences env b acc
  | .letE _ _ v b _ => occurrences env b (occurrences env v acc)
  | .mdata _ b | .proj _ _ b => occurrences env b acc
  | _ => acc

/-- The module that defines `n`. -/
def moduleOf? (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  return (← env.header.modules[idx.toNat]?).module

/-- Whether `m` is a module of the specification.

It is under `scope`, which is `EthLib` unless `--root` names another directory.

It is also outside every proof and export tree. -/
def isSpecModule (scope m : Name) : Bool :=
  scope.isPrefixOf m && !m.components.contains `Proofs && !m.components.contains `Exports

/-- Whether `n` is a declaration Lean generates from another one, which repeats its source.

The kernel's copy of a recursion, `foo._f`, `foo._unary` or `foo._mutual`, is kept.

It holds each site once. -/
def isGenerated (n : Name) : Bool :=
  match n with
  | .str _ s =>
    -- `foo._unsafe_rec` is the compiled copy of a recursive definition.
    --
    -- The body of a `partial def` is only there, so the check does not see it.
    --
    -- `lake exe check-decls` rejects `partial` in the specification.
    --
    -- `foo._sunfold` is the one-step unfolding of a structural recursion.
    --
    -- `foo.eq_def`, `foo.eq_unfold` and `foo.eq_1`, `foo.eq_2`, ... are equation lemmas.
    s == "_unsafe_rec" || s == "_sunfold" || s == "eq_def" || s == "eq_unfold" ||
      (s.startsWith "eq_" && (s.drop 3).all Char.isDigit) ||
      -- `foo._proof_3` is a proof obligation, stated over the source's terms.
      (s.startsWith "_proof_" && (s.drop 7).all Char.isDigit) ||
      -- `foo.match_2` is a matcher, and `foo.match_2.splitter` its splitter.
      (s.startsWith "match_" && (s.drop 6).all Char.isDigit) ||
      s == "splitter"
  | _ => false

/-- One site: the declaration, what part of it, the accessor and its count. -/
structure Site where
  decl : Name
  part : String
  accessor : Name
  count : Nat

/-- For each accessor, the larger of its counts in `a` and in `b`. -/
def larger (a b : NameMap Nat) : NameMap Nat :=
  b.toList.foldl (init := a) fun acc (n, k) => acc.insert n (max k (acc.getD n 0))

/-- Every site in a declaration of the specification.

It reads what the kernel accepted, not the source.

A comment or a string that spells `]!` is no finding, and a macro that hides one still is. -/
def sites (env : Environment) (scope : Name) : Array (Name × Site) := Id.run do
  let mut out := #[]
  for (n, c) in env.constants.toList do
    let some m := moduleOf? env n | continue
    unless isSpecModule scope m do continue
    -- Generated declarations, such as equation lemmas, repeat their source and are skipped.
    if isGenerated n then continue
    -- A `meta` definition runs only while a module elaborates, so it is no part of the rules.
    if isMarkedMeta env n then continue
    let found : Option (String × NameMap Nat) := match c with
      -- A definition is searched in its type and its value.
      --
      -- Lean can copy a site of the type into the value, filling an explicit argument from it.
      --
      -- For example, take a definition of type `Decidable (b.get! 0 = 1)`.
      --
      -- Its source value `decEq _ _` elaborates to `decEq (b.get! 0) 1`, with the site again.
      --
      -- So a definition counts each accessor once over its type and value.
      --
      -- It takes the larger of the two counts, not their sum.
      --
      -- Two different sites, one in the type and one in the value, then count as one.
      --
      -- A copy that Lean makes inside the value, from an expected type there, still counts again.
      | .defnInfo v =>
        some ("definition", larger (occurrences env v.type {}) (occurrences env v.value {}))
      | .opaqueInfo v =>
        some ("definition", larger (occurrences env v.type {}) (occurrences env v.value {}))
      -- A theorem is searched in its statement only: its proof computes nothing.
      | .thmInfo v => some ("statement", occurrences env v.type {})
      | _ => none
    let some (part, counts) := found | continue
    for (a, k) in counts.toList do
      out := out.push (m, ⟨n, part, a, k⟩)
  return out

/-- The source lines of `n`.

A generated name, such as `foo._f`, takes those of the nearest prefix that has them. -/
partial def lines? (env : Environment) (n : Name) : Option (Nat × Nat) :=
  match declRangeExt.find? (level := .server) env n with
  | some r => some (r.range.pos.line, r.range.endPos.line)
  | none => match n with
    | .str p _ | .num p _ => lines? env p
    | .anonymous => none

/-- The name a reader knows a site by.

The kernel's copy of a recursion, `foo._f`, `foo._unary` or `foo._mutual`, is reported as `foo`.

A private name is reported without its private prefix. -/
def displayName (n : Name) : Name :=
  let n := match n with
    | .str p s => if s == "_f" || s == "_unary" || s == "_mutual" then p else n
    | _ => n
  privateToUserName n

/-- The modules of the specification under the root directory.

They are the `.lean` files under the root directory, outside the proof and export trees. -/
partial def specModules (scope : Name) (dir : System.FilePath) (pre : Name) : IO (Array Name) := do
  let mut out := #[]
  -- The directory is read, not the imports of the root file of the library.
  --
  -- So a module that the library does not import is not skipped.
  --
  -- The build leaves it out, and its import fails.
  for entry in ← dir.readDir do
    let path := entry.path
    if ← path.isDir then
      out := out ++ (← specModules scope path (pre.str entry.fileName))
    else if path.extension == some "lean" then
      let m := pre.str (path.fileStem.getD "")
      if isSpecModule scope m then out := out.push m
  return out

/-- One entry of a list: the accessor, the declaration, the count and the comment after `#`. -/
structure Entry where
  accessor : Name
  decl : Name
  count : Nat
  comment : String

/-- A list: one `accessor declaration count` per line, with an optional `# comment` after it.

Lines that hold only a comment, and blank lines, are ignored. -/
def readList (path : System.FilePath) : IO (List Entry) := do
  let lines ← IO.FS.lines path
  return lines.toList.filterMap fun line =>
    let (body, comment) := match line.splitOn "#" with
      | body :: rest => (body, ("#".intercalate rest).trimAscii.toString)
      | [] => ("", "")
    match body.splitOn " " |>.filter (· ≠ "") with
    | [a, d, k] => k.toNat?.map fun k => ⟨a.toName, d.toName, k, comment⟩
    | _ => none

/-- Whether an entry of the list of the sources names an index default, the only kind it holds. -/
def isIndexDefault (a : Name) : Bool :=
  indexDefaults.contains a || a == ``Option.getD

/-- Entry point: `check-accessors`, with these options.

- `--list` prints every site as `module part accessor declaration count first-line last-line`.
- `--print` prints the sites in the format of the baseline, to create it once.
- Otherwise the sites, summed over each declaration, must match the two lists exactly.
- `--root` reads the modules under `DIR` in place of `EthLib`.
- `--baseline` reads `FILE` in place of `scripts/check_accessors_baseline.txt`.
- `--sources` reads `FILE` in place of `scripts/check_accessors_sources.txt`.
- `--fixtures` lets the baseline hold `!` accessors, which the fixtures plant.

It is `unsafe` because loading the environment extensions runs their initializers. -/
unsafe def run (args : List String) : IO UInt32 := do
  let baselinePath : System.FilePath := match args.dropWhile (· != "--baseline") with
    | _ :: p :: _ => p
    | _ => "scripts/check_accessors_baseline.txt"
  let sourcesPath : System.FilePath := match args.dropWhile (· != "--sources") with
    | _ :: p :: _ => p
    | _ => "scripts/check_accessors_sources.txt"
  -- The last part of the root directory is the prefix of the names of its modules.
  --
  -- `scripts/test_check_accessors.sh` points the root at fixtures in `scripts/CheckAccessorsTest`.
  let root : System.FilePath := match args.dropWhile (· != "--root") with
    | _ :: p :: _ => p
    | _ => "EthLib"
  -- A root such as `dir/` has no last part, and would scan under a wrong prefix.
  --
  -- So it exits with 2.
  let some last := root.fileName
    | IO.eprintln s!"check-accessors: the root {root} has no last part to name its modules"
      return 2
  let scope : Name := .mkSimple last
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let mods ← specModules scope root scope
  -- `.private` loads the bodies of private and non-exposed definitions too.
  let env ← importModules (mods.map fun m => { module := m }) {} (trustLevel := 1024)
    (loadExts := true) (level := .private)
  -- A scan that sees no definition would pass once the baseline is empty, so it fails.
  let scanned := env.constants.toList.countP fun (n, c) =>
    c matches .defnInfo _ && (moduleOf? env n).any (isSpecModule scope)
  if scanned == 0 then
    IO.eprintln "check-accessors: no definition of the specification was loaded"
    return 3
  let found := sites env scope
  if args.contains "--list" then
    for (m, s) in found do
      let (a, b) := (lines? env s.decl).getD (0, 0)
      IO.println s!"{m}\t{s.part}\t{s.accessor}\t{s.decl}\t{s.count}\t{a}\t{b}"
    return 0
  -- Sum over the parts of a declaration: the list names call sites, not where Lean stores them.
  --
  -- A site is named by the accessor it calls and its declaration, with a count.
  --
  -- For example, `GetElem?.getElem! EthLib.Serialization.Ssz.Desc.resolveStep 1` is one entry.
  --
  -- A line number would change with every edit above the site, so the list uses names.
  let mut totals : Std.HashMap (Name × Name) Nat := {}
  for (_, s) in found do
    let key := (s.accessor, displayName s.decl)
    totals := totals.insert key (totals.getD key 0 + s.count)
  let entries := totals.toArray.qsort fun ((a, d), _) ((a', d'), _) =>
    d.toString < d'.toString || (d == d' && a.toString < a'.toString)
  if args.contains "--print" then
    for ((a, d), k) in entries do
      IO.println s!"{a} {d} {k}"
    return 0
  -- A new site fails the check, and so does an entry that does not match.
  let baseline ← readList baselinePath
  let sources ← readList sourcesPath
  let mut failed := false
  -- The specification holds no `!` accessor, so the baseline lists only index defaults.
  unless args.contains "--fixtures" do
    for e in baseline do
      unless isIndexDefault e.accessor do
        IO.println s!"not an index default, in the baseline: {e.accessor} {e.decl}"
        failed := true
  -- Each entry of the list of the sources is an index default, with the rule of its source.
  --
  -- A `!` accessor or a panic is never a rule of a source, so it cannot be listed there.
  for e in sources do
    unless isIndexDefault e.accessor do
      IO.println s!"not an index default, in the list of the sources: {e.accessor} {e.decl}"
      failed := true
    if e.comment.isEmpty then
      IO.println s!"no rule of the source after #: {e.accessor} {e.decl} {e.count}"
      failed := true
  for ((a, d), k) in entries do
    let listed := (baseline ++ sources).filter fun e => e.accessor == a && e.decl == d
    match listed with
    | [] =>
      IO.println s!"new: {a} {d} {k}"
      failed := true
    | [e] =>
      if k > e.count then
        IO.println s!"more than listed: {a} {d} {k}, listed {e.count}"
        failed := true
      else if k < e.count then
        IO.println s!"fewer than listed, lower the entry: {a} {d} {k}, listed {e.count}"
        failed := true
    -- One site is in one list: the baseline, or the list of the sources.
    | _ =>
      IO.println s!"listed more than once: {a} {d}"
      failed := true
  for (list, entries) in [("baseline", baseline), ("sources", sources)] do
    for e in entries do
      unless totals.contains (e.accessor, e.decl) do
        IO.println s!"stale {list} entry, no longer found: {e.accessor} {e.decl} {e.count}"
        failed := true
  let total := entries.foldl (fun s (_, k) => s + k) 0
  IO.println (s!"check-accessors: {mods.size} modules, {total} sites in {entries.size} entries, " ++
    s!"baseline {baseline.length} entries, sources {sources.length} entries")
  return if failed then 1 else 0

end CheckAccessors

unsafe def main (args : List String) : IO UInt32 := CheckAccessors.run args
