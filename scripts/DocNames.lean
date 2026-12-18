import Lean

/-!
# `DocNames`

Finds the declarations and namespaces of the compiled environment that a list of names can denote.

`scripts/check_doc_names.py` runs it on the names in backticks of the Markdown documents.

It reads the names from the standard input, one per line.

A name denotes each declaration or namespace whose full name ends with it, part by part.

So `Json.read_eq_some_iff` denotes `EthLib.Base.Json.read_eq_some_iff`, and `son.read_eq_some_iff` does not.

It prints one line for each name and each module that declares something the name denotes.

The line is the name, a tab and the module, which is empty for a namespace.

A name that denotes nothing prints no line.

The arguments name the modules to import, by default `EthLib`, `EthLib.Proofs` and `EthLib.Exports`.

It exits with 4 on an error.
-/

open Lean

namespace DocNames

/-- The names that end `name`, part by part: `c`, `b.c` and `a.b.c` for `a.b.c`. -/
def suffixes (name : Name) : List Name :=
  let parts := name.components
  (List.range parts.length).map fun dropped => Name.fromComponents (parts.drop dropped)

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

unsafe def run (args : List String) : IO UInt32 := do
  let modules := if args.isEmpty then [`EthLib, `EthLib.Proofs, `EthLib.Exports]
    else args.map String.toName
  initSearchPath (← findSysroot)
  -- The server level keeps the private declarations, which a document can name too.
  let env ← importModules (modules.toArray.map fun m => { module := m }) {} (level := .server)
  let lines := (← (← IO.getStdin).readToEnd).splitOn "\n" |>.filter (!·.isEmpty)
  let wanted : Std.HashSet Name := lines.foldl (init := {}) fun set line => set.insert line.toName
  -- A private declaration counts under the name that its source gives it.
  let found := env.constants.fold (init := {}) fun found name _ =>
    record wanted found (privateToUserName name) (moduleOf env name)
  let found := (namespacesExt.getState env).fold (init := found) fun found name _ =>
    record wanted found name .anonymous
  let out ← IO.getStdout
  for line in lines do
    let modules := (found.getD line.toName {}).toList.map fun module =>
      if module.isAnonymous then "" else toString module
    for module in modules.toArray.qsort (· < ·) do
      out.putStrLn s!"{line}\t{module}"
  return 0

end DocNames

unsafe def main (args : List String) : IO UInt32 := do
  try
    DocNames.run args
  catch e =>
    IO.eprintln s!"doc-names: {e}"
    return 4
