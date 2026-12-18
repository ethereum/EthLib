import Lean

/-!
# `DocNames`

Finds the declarations, namespaces and modules that names in backticks of the documents denote.

`scripts/check_doc_names.py` runs it.
-/

open Lean

namespace DocNames

/-- The name of some parts, in order. -/
def ofParts (parts : List Name) : Name :=
  -- `Name.append` refuses a part of a hygienic name, so each part is added as it is.
  parts.foldl (init := .anonymous) fun name part =>
    match part with
    | .str _ s => .str name s
    | .num _ k => .num name k
    | .anonymous => name

/-- The names that end `name`, part by part: `c`, `b.c` and `a.b.c` for `a.b.c`. -/
def suffixes (name : Name) : List Name :=
  let parts := name.components
  (List.range parts.length).map fun dropped => ofParts (parts.drop dropped)

/-- The proper prefixes of a name: `a` and `a.b` for `a.b.c`. -/
def prefixes (name : Name) : List Name :=
  let parts := name.components
  (List.range (parts.length - 1)).map fun kept => ofParts (parts.take (kept + 1))

/-- What a name denotes, in a module: a declaration, a namespace or the module itself. -/
inductive Kind where
  | declaration
  | «namespace»
  | module
  deriving BEq, Hashable

/-- The word that the output gives for a kind. -/
def Kind.word : Kind → String
  | .declaration => "declaration"
  | .namespace => "namespace"
  | .module => "module"

/-- Adds a module and a kind to what each wanted name that ends `name` denotes. -/
def record (wanted : Std.HashSet Name) (found : Std.HashMap Name (Std.HashSet (Name × Kind)))
    (name module : Name) (kind : Kind) : Std.HashMap Name (Std.HashSet (Name × Kind)) :=
  (suffixes name).foldl (init := found) fun found suffix =>
    if wanted.contains suffix then
      found.alter suffix fun seen => some ((seen.getD {}).insert (module, kind))
    else found

/-- The module that declares `name`, or the anonymous name if it is not imported. -/
def moduleOf (env : Environment) (name : Name) : Name := Id.run do
  let some idx := env.getModuleIdxFor? name | return .anonymous
  return (env.header.modules[idx.toNat]?.map (·.module)).getD .anonymous

/-- Reads names on the standard input, one per line, and prints what each denotes, and where. -/
unsafe def run (args : List String) : IO UInt32 := do
  -- The arguments name the modules to import, by default the roots of the three default libraries.
  let modules := if args.isEmpty then [`EthLib, `EthLib.Proofs, `EthLib.Exports]
    else args.map String.toName
  initSearchPath (← findSysroot)
  -- Lean v4.36.0 `Lean.importModules`: `.private` loads the private declarations too.
  --
  -- A document can name one.
  let env ← importModules (modules.toArray.map fun m => { module := m }) {} (level := .private)
  let lines := (← (← IO.getStdin).readToEnd).splitOn "\n" |>.filter (!·.isEmpty)
  let wanted : Std.HashSet Name := lines.foldl (init := {}) fun set line => set.insert line.toName
  -- A name denotes each declaration, namespace or module whose name ends with it, part by part.
  --
  -- So `Json.read` denotes `EthLib.Base.Json.read`, and `son.read` does not.
  --
  -- A private declaration counts under the name that its source gives it.
  --
  -- Each proper prefix of a declaration's name is a namespace, counted in the declaration's module.
  --
  -- So a file given for a namespace must declare a name in it.
  let found := env.constants.fold (init := {}) fun found name _ =>
    let user := privateToUserName name
    let module := moduleOf env name
    (prefixes user).foldl (init := record wanted found user module .declaration)
      fun found space => record wanted found space module .namespace
  -- A module counts too, as the module that declares it.
  let found := env.header.moduleNames.foldl (init := found) fun found module =>
    record wanted found module module .module
  -- One line for each name and each module of what it denotes: the name, the module and the kind.
  --
  -- Tabs separate them, and a name that denotes nothing prints no line.
  let out ← IO.getStdout
  for line in lines do
    let rows := (found.getD line.toName {}).toList.map fun (module, kind) =>
      s!"{line}\t{module}\t{kind.word}"
    for row in rows.toArray.qsort (· < ·) do
      out.putStrLn row
  return 0

end DocNames

/-- Runs the tool, and exits with 4 on an error. -/
unsafe def main (args : List String) : IO UInt32 := do
  try
    DocNames.run args
  catch e =>
    IO.eprintln s!"doc-names: {e}"
    return 4
