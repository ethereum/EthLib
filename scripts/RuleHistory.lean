import Lean

/-!
# `RuleHistory`

Writes the value of each fork-indexed rule at each fork, so that a change at an earlier fork shows.

`tests/execution/history/README.md` says why the file exists and how a pull request changes it.

A rule is a definition of the execution layer or of `Base` whose value depends only on the fork.

- `lake exe rule-history` writes `tests/execution/history/rules.tsv`.
- `lake exe rule-history --check` fails if that file differs, and prints the changed lines.

It exits with 1 when the file differs, 2 on an unknown argument, and 3 when it finds no rule.

It also exits with 3 when it finds no fork type.

It exits with 4 on any other error.
-/

open Lean Meta

namespace RuleHistory

/-- What the tool reads, and the file it writes.

Four options replace the defaults, for the fixtures of `scripts/test_rule_history.sh`. -/
structure Config where
  /-- The modules whose rules are read, with the declarations that they import.

  By default, the two modules of the execution layer and of `Base`.

  `--module M` reads the rules of module `M`, in place of the two default modules. -/
  modules : Array Name := #[`EthLib.Execution, `EthLib.Base]
  /-- The namespaces in which a rule is looked for.

  `--scope N` reads only the declarations under the namespace `N`. -/
  scopes : List Name := [`EthLib.Execution, `EthLib.Base]
  /-- The namespace of the fork type `Fork` and of `Since`, which gives a value from a fork on.

  `--base B` reads them under `B`, in place of `Base`. -/
  base : Name := `EthLib.Base
  /-- The snapshot, relative to the repository root.

  `--file F` writes or checks the file `F`. -/
  file : System.FilePath := "tests/execution/history/rules.tsv"
  /-- Whether to compare with the file instead of writing it. -/
  check : Bool := false

/-- The fork type. -/
def Config.forkType (c : Config) : Name := c.base ++ `Fork

/-- The type constructor that gives a value only from a fork on. -/
def Config.sinceType (c : Config) : Name := c.base ++ `Since

/-- How a rule's value at one fork is read. -/
inductive Shape where
  /-- A constant `Nat` or `UInt64`. -/
  | const
  /-- `Fork → Nat`. -/
  | nat
  /-- `Fork → E → Nat`, where `E` is an enumeration such as `Bool`, at the constructor `ctor`.

  `index` is the position of `ctor` in `E`, which orders the lines. -/
  | enum (index : Nat) (ctor : Name)
  /-- `Fork → Option Nat`. -/
  | option
  /-- `Fork → S`, one field of `S` of type `Nat` or `UInt64`. -/
  | field (proj : Name)
  /-- `(fork : Fork) → Since first fork S`, one field of `S` of type `Nat` or `UInt64`. -/
  | since (first : Name) (proj : Name)
  deriving Inhabited

/-- One rule: the declaration and how to read it. -/
structure Rule where
  decl : Name
  shape : Shape
  deriving Inhabited

/-- The `Nat` type. -/
def natE : Expr := mkConst ``Nat

/-- The `UInt64` type. -/
def uint64E : Expr := mkConst ``UInt64

/-- The type `Option Nat`. -/
def optNatE : Expr := mkApp (mkConst ``Option [Level.zero]) natE

/-- The projections of the fields of `S` whose type is `Nat` or `UInt64`, in field order. -/
def natFields (env : Environment) (s : Name) : List Name :=
  if !isStructure env s then [] else
    (getStructureFields env s).toList.filterMap fun f =>
      let proj := s ++ f
      match env.find? proj with
      | some info =>
        match info.type with
        | .forallE _ (.const s' []) (.const t []) _ =>
          if s' == s && (t == ``Nat || t == ``UInt64) then some proj else none
        | _ => none
      | none => none

/-- The constructors of `e`, if it is an enumeration: no parameter, no index, no field. -/
def enumCtors (env : Environment) (e : Name) : Option (List Name) :=
  match env.find? e with
  | some (.inductInfo info) =>
    -- Each constructor of an enumeration has the type itself as its type.
    let nullary := info.ctors.all fun c => (env.find? c).any (·.type == .const e [])
    if info.numParams == 0 && info.numIndices == 0 && nullary then some info.ctors else none
  | _ => none

/-- The shapes of `E → Nat` for an enumeration `E` other than the fork type, one per constructor.

A second fork argument is not an enumeration rule, so a helper of two forks is skipped. -/
def enumShapes (c : Config) (env : Environment) : Expr → List Shape
  | .forallE _ (.const e []) (.const ``Nat []) _ =>
    if e == c.forkType then [] else
    match enumCtors env e with
    | some ctors => (List.range ctors.length).zip ctors |>.map fun (i, ctor) => .enum i ctor
    | none => []
  | _ => []

/-- The ways to read a declaration of type `ty`, or none if it is not a rule.

The rules are found by their type, so a new rule is listed without editing this file.

A type with none of the shapes below, such as a list of addresses or an opcode table, is skipped.

So is a rule that takes another argument, such as a preset or a chain configuration. -/
def shapesOf (c : Config) (env : Environment) (ty : Expr) : List Shape :=
  -- A constant of type `Nat` or `UInt64` gives one value for every fork.
  if ty == natE || ty == uint64E then [.const] else
  match ty with
  | .forallE _ (.const d []) body _ =>
    if d != c.forkType then [] else
    if !body.hasLooseBVars then
      -- A rule from the fork to `Nat` gives one value per fork.
      if body == natE then [.nat]
      -- A rule from the fork to `Option Nat` gives one value per fork, or none.
      else if body == optNatE then [.option]
      else match enumShapes c env body, body with
        -- A rule from the fork and an enumeration to `Nat` gives a value per fork and constructor.
        | shapes@(_ :: _), _ => shapes
        -- A rule from the fork to a structure gives one value per field of type `Nat` or `UInt64`.
        | [], .const s [] => (natFields env s).map .field
        | _, _ => []
    else
      -- `Since first fork S`, where `fork` is the bound variable.
      --
      -- A rule whose structure is given from a fork on gives those values from that fork on.
      --
      -- It gives none before that fork.
      match body.getAppFn.constName?, body.getAppArgs with
      | some k, #[.const first [], .bvar 0, .const s []] =>
        if k == c.sinceType then (natFields env s).map (.since first) else []
      | _, _ => []
  | _ => []

/-- A key that orders the shapes of one declaration. -/
def shapeKey : Shape → String
  | .const => "0"
  | .nat => "1"
  -- The position, padded to four digits, keeps the order of the constructors.
  | .enum i _ => s!"2{"".pushn '0' (4 - (toString i).length)}{i}"
  | .option => "3"
  | .field p => s!"4{p}"
  | .since _ p => s!"5{p}"

/-- Every rule of the loaded modules, sorted by name. -/
def rules (c : Config) (env : Environment) : Array Rule := Id.run do
  let mut out := #[]
  for (n, info) in env.constants.map₁.foldl (fun acc n info => (n, info) :: acc) [] do
    let .defnInfo d := info | continue
    unless d.levelParams.isEmpty do continue
    unless c.scopes.any (·.isPrefixOf n) do continue
    -- The order of the forks is not a rule.
    if n.isInternalDetail || c.forkType.isPrefixOf n || isInstanceCore env n then continue
    for shape in shapesOf c env d.type do
      out := out.push { decl := n, shape }
  return out.qsort fun a b =>
    a.decl.toString < b.decl.toString ||
      (a.decl == b.decl && shapeKey a.shape < shapeKey b.shape)

/-- The constructors of the fork type, in the order of the type, or none if it is missing.

The tool reads the forks from the type, so it never names the last fork. -/
def forks (c : Config) (env : Environment) : Option (List Name) :=
  match env.find? c.forkType with
  | some (.inductInfo info) => some info.ctors
  | _ => none

/-- The field `p` of `e`, read as a term of type `Nat`. -/
def fieldTerm (p : Name) (e : Expr) : MetaM Expr := do
  let read := mkApp (mkConst p) e
  match (← getConstInfo p).type with
  | .forallE _ _ (.const ``UInt64 []) _ => return mkApp (mkConst ``UInt64.toNat) read
  | _ => return read

/-- The constant `d`, read as a term of type `Nat`. -/
def constTerm (d : Name) : MetaM Expr := do
  match (← getConstInfo d).type with
  | .const ``UInt64 [] => return mkApp (mkConst ``UInt64.toNat) (mkConst d)
  | _ => return mkConst d

/-- The value of a rule at a fork, as a term of type `Option Nat`. -/
def valueTerm (fs : List Name) (r : Rule) (fork : Name) : MetaM Expr := do
  let some_ (e : Expr) := mkApp2 (mkConst ``Option.some [Level.zero]) natE e
  let at_ := mkApp (mkConst r.decl) (mkConst fork)
  match r.shape with
  | .const => return some_ (← constTerm r.decl)
  | .nat => return some_ at_
  | .enum _ c => return some_ (mkApp at_ (mkConst c))
  | .option => return at_
  | .field p => return some_ (← fieldTerm p at_)
  | .since first p =>
    if fs.idxOf first ≤ fs.idxOf fork then
      -- The compiler erases the proof that the fork is reached, so `lcProof` stands in for it.
      let reached ← mkAppM ``LE.le #[mkConst first, mkConst fork]
      return some_ (← fieldTerm p (mkApp at_ (mkApp (mkConst ``lcProof) reached)))
    else
      return mkApp (mkConst ``Option.none [Level.zero]) natE

/-- The values of a rule at every fork, in the order of the forks.

They are read from compiled code, so the tool runs after `lake build EthLib`. -/
unsafe def values (fs : List Name) (r : Rule) : MetaM (List (Option Nat)) := do
  let terms ← fs.mapM (valueTerm fs r)
  let list ← mkListLit optNatE terms
  -- `lcProof` makes the term unsafe, which is fine for a term that is only run.
  evalExpr (List (Option Nat)) (mkApp (mkConst ``List [Level.zero]) optNatE) list
    (safety := .unsafe)

/-- The name of a declaration, without the `EthLib.` prefix. -/
def shortName (n : Name) : String :=
  (n.replacePrefix `EthLib .anonymous).toString

/-- The last component of a name. -/
def lastName (n : Name) : String :=
  match n with
  | .str _ s => s
  | _ => n.toString

/-- The rule as text, with `·` for the fork. -/
def ruleText (r : Rule) : String :=
  let d := shortName r.decl
  match r.shape with
  | .const => d
  | .nat | .option => s!"{d} ·"
  | .enum _ c => s!"{d} · {lastName c}"
  | .field p => s!"({d} ·).{lastName p}"
  | .since _ p => s!"({d} · _).{lastName p}"

/-- A value as text: `some v` and `none` where the rule may have no value. -/
def literal (r : Rule) : Option Nat → String
  | none => "none"
  | some v => match r.shape with
    | .option | .since .. => s!"some {v}"
    | _ => toString v

/-- The lines of the snapshot: rule, fork and value, separated by tabs. -/
def snapshotLines (fs : List Name) (rs : Array (Rule × List (Option Nat))) : List String :=
  rs.toList.flatMap fun (r, vs) =>
    match r.shape, vs with
    | .const, v :: _ => [s!"{ruleText r}\t-\t{literal r v}"]
    | .const, [] => []
    | _, _ => (fs.zip vs).map fun (f, v) => s!"{ruleText r}\t{lastName f}\t{literal r v}"

/-- The text of the snapshot file. -/
def snapshotText (fs : List Name) (rs : Array (Rule × List (Option Nat))) : String :=
  let header := [
    "# Generated by `lake exe rule-history` from compiled code. Do not edit by hand.",
    "# Each line is a rule, a fork (- for a constant) and the value that the code computes.",
    "# A pull request that changes a line names the source that requires the new value."]
  "\n".intercalate (header ++ snapshotLines fs rs) ++ "\n"

/-- Read the options, or fail with the usage. -/
def parse : Config → List String → Except String Config
  | c, [] => .ok c
  | c, "--check" :: rest => parse { c with check := true } rest
  | c, "--module" :: m :: rest =>
    -- The first `--module` replaces the default modules, and later ones add to it.
    let mods := if c.modules == ({} : Config).modules then #[] else c.modules
    parse { c with modules := mods.push m.toName } rest
  | c, "--scope" :: s :: rest =>
    let scopes := if c.scopes == ({} : Config).scopes then [] else c.scopes
    parse { c with scopes := scopes ++ [s.toName] } rest
  | c, "--base" :: b :: rest => parse { c with base := b.toName } rest
  | c, "--file" :: f :: rest => parse { c with file := f } rest
  | _, a :: _ => .error s!"unknown argument {a}"

/-- The usage line. -/
def usage : String :=
  "usage: lake exe rule-history [--check] [--module M]... [--scope N]... [--base B] [--file F]"

/-- The lines of a text, where a line end closes each line instead of opening an empty one. -/
def fileLines (s : String) : List String :=
  if s.isEmpty then [] else
    let ls := s.splitOn "\n"
    if s.endsWith "\n" then ls.dropLast else ls

/-- The line at a zero-based position, with a mark for a blank line or a line past the end. -/
def shownLine (lines : List String) (i : Nat) : String :=
  match lines[i]? with
  | some "" => "(blank line)"
  | some l => l
  | none => "(past the last line)"

unsafe def run (args : List String) : IO UInt32 := do
  -- An unknown argument exits with 2.
  if let .error e := parse {} args then
    IO.eprintln e
    IO.eprintln usage
    return 2
  let .ok c := parse {} args | return 2
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (c.modules.map fun m => { module := m }) {} (loadExts := true)
  let ctx : Core.Context := { fileName := "<rule-history>", fileMap := default }
  -- No fork type exits with 3.
  let some fs := forks c env | do
    IO.eprintln s!"rule-history: no inductive type {c.forkType} in the loaded modules"
    return 3
  let rs := rules c env
  -- No rule exits with 3.
  if rs.isEmpty then
    IO.eprintln s!"rule-history: no rule under {c.scopes} in the loaded modules"
    return 3
  let act : MetaM (Array (Rule × List (Option Nat))) := rs.mapM fun r => do
    return (r, ← values fs r)
  let (vals, _) ← (act.run' {} |>.toIO ctx { env })
  let text := snapshotText fs vals
  if c.check then
    -- A missing file is not an error: the check exits with 1 and lists every line with text as new.
    --
    -- A file that exists but cannot be read is an error, which exits with 4.
    let old ← if ← c.file.pathExists then IO.FS.readFile c.file else pure ""
    if old == text then
      IO.println s!"rule-history: {vals.size} rules at {fs.length} forks agree with {c.file}"
      return 0
    let oldLines := fileLines old
    let newLines := fileLines text
    -- A blank line holds no value, so only the lines with text count as new or gone.
    let gone := oldLines.filter fun l => !l.isEmpty && !newLines.contains l
    let added := newLines.filter fun l => !l.isEmpty && !oldLines.contains l
    if oldLines == newLines then
      -- The code ends its text with a line end, so the file lacks only that one.
      --
      -- An editor can remove it, and the check says so.
      IO.println s!"- line {oldLines.length}: {shownLine oldLines (oldLines.length - 1)}"
      IO.eprintln s!"rule-history: {c.file} has no line end after its last line"
      IO.eprintln "Run `lake exe rule-history` to rewrite the file."
      return 1
    if gone.isEmpty && added.isEmpty then
      -- Both hold the same lines with text, so they differ in order or in the count of a line.
      --
      -- They can also differ by a blank line.
      --
      -- No line with text is new or gone, so the check prints the first line that differs.
      --
      -- It prints that line as the file holds it and as the code computes it.
      let i := ((oldLines.zip newLines).takeWhile fun (a, b) => a == b).length
      IO.println s!"- line {i + 1}: {shownLine oldLines i}"
      IO.println s!"+ line {i + 1}: {shownLine newLines i}"
      IO.eprintln s!"rule-history: {c.file} holds the lines of the code in another order or count"
      IO.eprintln "Run `lake exe rule-history` to rewrite the file."
      return 1
    for l in gone do IO.println s!"- {l}"
    for l in added do IO.println s!"+ {l}"
    IO.eprintln s!"rule-history: the code computes other values than {c.file}"
    IO.eprintln "If the change is intended, run `lake exe rule-history` to rewrite the file."
    IO.eprintln "Then name the source of each changed line in the pull request."
    return 1
  if let some d := c.file.parent then IO.FS.createDirAll d
  IO.FS.writeFile c.file text
  IO.println s!"rule-history: wrote {vals.size} rules at {fs.length} forks to {c.file}"
  return 0

end RuleHistory

/-- Runs the tool, and exits with 4 on an error, so that an error never reads as a changed value.

Such an error is, for instance, a module that is not built. -/
unsafe def main (args : List String) : IO UInt32 := do
  try
    RuleHistory.run args
  catch e =>
    IO.eprintln s!"rule-history: {e}"
    return 4
