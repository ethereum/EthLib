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

/-- Adds `module` to the modules of each wanted name that ends `name`. -/
def record (wanted : Std.HashSet Name) (found : Std.HashMap Name (Std.HashSet Name))
    (name module : Name) : Std.HashMap Name (Std.HashSet Name) :=
  (suffixes name).foldl (init := found) fun found suffix =>
    if wanted.contains suffix then
      found.alter suffix fun modules => some ((modules.getD {}).insert module)
    else found

/-- The module that declares `name`, or the anonymous name if it is not imported. -/
def moduleOf (env : Environment) (name : Name) : Name := Id.run do
  let some idx := env.getModuleIdxFor? name | return .anonymous
  return (env.header.modules[idx.toNat]?.map (·.module)).getD .anonymous

/-- Reads names on the standard input, one per line, and prints the modules of what each denotes. -/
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
  -- Each proper prefix of a declaration's name is a namespace.
  let found := env.constants.fold (init := {}) fun found name _ =>
    let user := privateToUserName name
    (prefixes user).foldl (init := record wanted found user (moduleOf env name))
      fun found space => record wanted found space .anonymous
  -- A module counts too, as the module that declares it.
  let found := env.header.moduleNames.foldl (init := found) fun found module =>
    record wanted found module module
  -- One line for each name and each module of what it denotes: the name, a tab and the module.
  --
  -- The module is empty for a namespace, and a name that denotes nothing prints no line.
  let out ← IO.getStdout
  for line in lines do
    let modules := (found.getD line.toName {}).toList.map fun module =>
      if module.isAnonymous then "" else toString module
    for module in modules.toArray.qsort (· < ·) do
      out.putStrLn s!"{line}\t{module}"
  return 0

end DocNames

/-- Runs the tool, and exits with 4 on an error. -/
unsafe def main (args : List String) : IO UInt32 := do
  try
    DocNames.run args
  catch e =>
    IO.eprintln s!"doc-names: {e}"
    return 4
