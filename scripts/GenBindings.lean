import Lean

/-!
Generate the binding contract from Lean.

For each method of the Python extension, it reads the docstring of the operation that it exposes.

It also reads the code of each constructor of the error types that the method can raise.

It writes the C docstrings, the contract as JSON, and the type stub of the extension module.

It also writes the modules of the Python type aliases, which the stub imports.

With `--check`, it writes nothing, and fails when a file differs from what it would write.
-/

open Lean Meta

namespace GenBindings

/-- One method of the Python extension, as the table in `EthLib.Base.Exports.Bindings` gives it. -/
structure Binding where
  method : String
  operation : Name
  signature : String
  errors : List Name
  errorClass : Option String

/-- The table of methods, read from the compiled Lean table. -/
unsafe def readBindings (env : Environment) : IO (List Binding) := do
  let data ← IO.ofExcept <| env.evalConst
    (List (String × String × String × List String × Option String)) {}
    `EthLib.Exports.bindingsData
  return data.map fun (m, op, sig, errs, cls) =>
    { method := m, operation := op.toName, signature := sig, errors := errs.map (·.toName),
      errorClass := cls }

/-- One Python type alias, as the table in `EthLib.Base.Exports.Bindings` gives it. -/
structure Alias where
  pyModule : String
  name : String
  doc : String
  type : String

/-- The type aliases, read from the compiled Lean table; two aliases never share a name.

Every module of aliases is named `_types`, so the linter can leave each generated module out. -/
unsafe def readAliases (env : Environment) : IO (List Alias) := do
  let data ← IO.ofExcept <| env.evalConst (List (String × String × String × String)) {}
    `EthLib.Exports.pythonAliasesData
  let aliases := data.map fun (m, n, d, t) => { pyModule := m, name := n, doc := d, type := t }
  for a in aliases do
    if (aliases.filter (·.name == a.name)).length > 1 then
      throw (IO.userError s!"alias {a.name} is defined twice")
    unless a.pyModule.endsWith "._types" do
      throw (IO.userError s!"alias {a.name}: module {a.pyModule} is not named _types")
  return aliases

/-- The module constants of the extension, read from the compiled Lean table. -/
unsafe def readConstants (env : Environment) : IO (List String) :=
  IO.ofExcept <| env.evalConst (List String) {} `EthLib.Exports.pythonConstants

/-- A shared Python type, imported under a distinct name in the native stub. -/
structure TypeImport where
  pyModule : String
  name : String
  stubName : String

/-- Read shared types and reject names which would shadow another stub import. -/
unsafe def readTypeImports (env : Environment) (aliases : List Alias) : IO (List TypeImport) := do
  let data ← IO.ofExcept <| env.evalConst (List (String × String × String)) {}
    `EthLib.Exports.pythonTypeImportsData
  let imports := data.map fun (m, n, s) => { pyModule := m, name := n, stubName := s }
  for entry in imports do
    if (imports.filter (·.stubName == entry.stubName)).length > 1 ∨
        aliases.any (·.name == entry.stubName) then
      throw (IO.userError s!"stub type {entry.stubName} is imported twice")
  return imports

/-- The file of a Python module of the package, relative to the repository root. -/
def modulePath (pyModule : String) : System.FilePath :=
  "bindings/python" / (("/".intercalate (pyModule.splitOn ".")) ++ ".py")

/-- The identifiers of a Python type, in order, outside the quotes of a `Literal` value. -/
def identifiers (type : String) : List String :=
  let (words, last, _) := type.foldl (init := (([] : List String), "", false))
    fun (words, word, quoted) c =>
      if c == '\'' then (words, word, !quoted)
      else if quoted then (words, word, quoted)
      else if c.isAlphanum ∨ c == '_' then (words, word.push c, quoted)
      else if word.isEmpty then (words, word, quoted) else (word :: words, "", quoted)
  (if last.isEmpty then words else last :: words).reverse

/-- The names that a Python type may use besides the aliases and the imports in its scope. -/
def builtinNames : List String :=
  ["None", "bool", "bytes", "dict", "int", "list", "object", "str", "tuple", "Any", "Literal"]

/-- The special forms of `typing` that some of these Python types name. -/
def typingNames (types : List String) : List String :=
  ["Any", "Literal"].filter fun name => types.any fun type => (identifiers type).contains name

/-- Fail on a name of a Python type that is neither built in nor in scope.

An unknown name would only fail when Python imports the generated module. -/
def checkNames (context : String) (scope : List String) (type : String) : IO Unit := do
  for name in identifiers type do
    unless builtinNames.contains name ∨ scope.contains name do
      throw (IO.userError s!"{context}: {name} is not a known Python type")

/-- A Python type as the generated modules write it, with double-quoted `Literal` values. -/
def pythonType (type : String) : String := type.replace "'" "\""

/-- The parts of a Python type or parameter list between separators outside brackets and quotes.
-/
def splitTop (separator : Char) (text : String) : List String :=
  let (parts, last, _, _) := text.foldl (init := (([] : List String), "", (0 : Nat), false))
    fun (parts, part, depth, quoted) c =>
      if quoted then (parts, part.push c, depth, c != '\'')
      else if c == '\'' then (parts, part.push c, depth, true)
      else if c == separator ∧ depth == 0 then (part.trimAscii.toString :: parts, "", depth, false)
      else
        let depth := if c == '[' then depth + 1 else if c == ']' then depth - 1 else depth
        (parts, part.push c, depth, false)
  (last.trimAscii.toString :: parts).reverse

/-- The members of a union, split at each `|` outside brackets. -/
def unionMembers (type : String) : List String := splitTop '|' type

/-- One alias as Python code; a line over 100 columns breaks the union, one member per line. -/
def aliasText (a : Alias) : String :=
  let comments := "".intercalate ((a.doc.splitOn "\n").map fun line => s!"# {line}\n")
  let type := pythonType a.type
  let line := s!"{a.name}: TypeAlias = {type}"
  let members := (unionMembers a.type).map pythonType
  if line.length ≤ 100 ∨ members.length < 2 then s!"\n{comments}{line}\n"
  else
    let body := members.head! :: members.tail!.map ("| " ++ ·)
    s!"\n{comments}{a.name}: TypeAlias = (\n" ++
      "".intercalate (body.map fun m => s!"    {m}\n") ++ ")\n"

/-- The text of one module of type aliases. -/
def aliasModuleText (aliases : List Alias) : String := Id.run do
  let mut out := "# Generated by `lake exe gen-bindings` from Lean.\n# Do not edit.\n"
  let doc := "The Python types of the values that the extension takes and returns."
  out := out ++ s!"\"\"\"{doc}\"\"\"\n\n"
  let names := typingNames (aliases.map (·.type)) ++ ["TypeAlias"]
  out := out ++ s!"from typing import {", ".intercalate names}\n"
  for a in aliases do
    out := out ++ aliasText a
  out ++ "\n__all__ = [\n" ++ "".intercalate
    ((aliases.map (·.name)).mergeSort (· ≤ ·) |>.map fun n => s!"    \"{n}\",\n") ++ "]\n"

/-- The modules of type aliases, in the order of their first alias. -/
def aliasModules (aliases : List Alias) : List String :=
  aliases.foldl (fun acc a => if acc.contains a.pyModule then acc else acc ++ [a.pyModule]) []

/-- The files that the generator writes, relative to the repository root. -/
def docstringsPath : System.FilePath := "bindings/python/docstrings.h"
def contractPath : System.FilePath := "bindings/contract/contract.json"
def stubPath : System.FilePath := "bindings/python/ethlib/cryptography/_native.pyi"

/-- The code of each constructor of an error type, read by reducing its `code` function.

A constructor that passes on the code of the error it wraps has no code of its own, so `none`. -/
def ctorCodes (ty : Name) : MetaM (List (Name × Option Nat)) := do
  let some (.inductInfo info) := (← getEnv).find? ty | throwError "{ty} is not an inductive type"
  let code := ty ++ `code
  unless (← getEnv).contains code do throwError "{ty} has no code function"
  info.ctors.mapM fun ctor => do
    let cinfo ← getConstInfoCtor ctor
    forallTelescope cinfo.type fun xs _ => do
      -- Elaboration infers the parameters of the type, such as the error of a shuffle.
      let e := mkApp (mkConst ``UInt32.toNat) (← mkAppM code #[mkAppN (mkConst ctor) xs])
      let r ← instantiateMVars (← withTransparency .all <| whnf e)
      return (ctor, ← evalNat r)

/-- A string as a C string literal. -/
def cString (s : String) : String :=
  let body := s.foldl (init := "") fun acc c =>
    match c with
    | '"' => acc ++ "\\\""
    | '\\' => acc ++ "\\\\"
    | '\n' => acc ++ "\\n\"\n  \""
    | c => acc.push c
  "\"" ++ body ++ "\""

/-- The one-line docstring of a method: the first paragraph of its operation's docstring.

The contract keeps the whole docstring, with its warnings and its errors. -/
def methodDoc (_ : Binding) (doc : String) : String :=
  let first := (doc.trimAscii.toString.splitOn "\n\n").headD ""
  " ".intercalate ((first.splitOn "\n").map (·.trimAscii.toString))

/-- The text of `docstrings.h`. -/
def docstringsText (docs : List (Binding × String)) : String := Id.run do
  let mut out := "/* Generated by `lake exe gen-bindings` from Lean. Do not edit. */\n"
  out := out ++ "#ifndef ETHLIB_DOCSTRINGS_H\n#define ETHLIB_DOCSTRINGS_H\n\n"
  for (b, doc) in docs do
    out := out ++ s!"#define DOC_{b.method} \\\n  {cString (methodDoc b doc)}\n\n"
  out ++ "#endif /* ETHLIB_DOCSTRINGS_H */\n"

/-- The parameters of a signature, then the rest from the `)` that closes them.

The parameters close at the first `)` outside the brackets of a type. -/
def splitParameters : List Char → Nat → Bool → List Char → List Char × List Char
  | [], _, _, seen => (seen.reverse, [])
  | c :: rest, depth, quoted, seen =>
    -- A quoted `Literal` value holds no bracket or parenthesis of the signature.
    if quoted then splitParameters rest depth (c != '\'') (c :: seen)
    else if c == '\'' then splitParameters rest depth true (c :: seen)
    else if c == ')' ∧ depth == 0 then (seen.reverse, c :: rest)
    else
      let depth := if c == '[' then depth + 1 else if c == ']' then depth - 1 else depth
      splitParameters rest depth false (c :: seen)

/-- A signature whose parameters are positional-only.

Every method of the extension parses a tuple of arguments, so it rejects a keyword argument. -/
def positionalOnly (signature : String) : String :=
  match signature.toList with
  | '(' :: chars =>
    match splitParameters chars 0 false [] with
    | ([], _) => signature
    | (params, rest) => String.ofList ('(' :: params ++ ", /".toList ++ rest)
  | _ => signature

/-- The text of the type stub of the extension module. -/
def stubText (docs : List (Binding × String)) (aliases : List Alias)
    (imports : List TypeImport) (constants : List String) : String := Id.run do
  let mut out := "# Generated by `lake exe gen-bindings` from Lean.\n# Do not edit.\n\n"
  let names := typingNames (docs.map (·.1.signature)) |>.insert "Final" |>.mergeSort (· ≤ ·)
  out := out ++ s!"from typing import {", ".intercalate names}\n"
  for m in aliasModules aliases do
    let names := (aliases.filter (·.pyModule == m)).map (·.name) |>.mergeSort (· ≤ ·)
    out := out ++ s!"\nfrom {m} import {", ".intercalate names}"
  -- In a stub, `import X as X` re-exports `X`, which the extension does not have.
  for entry in imports do
    let target := if entry.name == entry.stubName then entry.name
      else s!"{entry.name} as {entry.stubName}"
    out := out ++ s!"\nfrom {entry.pyModule} import {target}"
  out := out ++ "\n\n\n"
  for name in constants do
    out := out ++ s!"{name}: Final[int]\n"
  let methods := docs.map fun (b, doc) =>
    let body := (methodDoc b doc).replace "\\" "\\\\" |>.replace "\"\"\"" "\\\"\\\"\\\""
    s!"def {b.method}{positionalOnly b.signature}:\n    \"\"\"{body}\"\"\"\n    ...\n"
  out ++ "\n\n" ++ "\n".intercalate methods

/-- The contract of one method, as JSON. -/
def methodJson (b : Binding) (doc : String) (codes : List (Name × List (Name × Option Nat))) :
    Json :=
  Json.mkObj [
    ("method", b.method),
    ("operation", b.operation.toString),
    ("signature", b.signature),
    ("summary", methodDoc b doc),
    ("docstring", doc.trimAscii.toString),
    ("error_class", match b.errorClass with | some c => toJson c | none => Json.null),
    ("errors", Json.arr (codes.toArray.map fun (ty, cs) => Json.mkObj [
      ("type", ty.toString),
      ("codes", Json.arr (cs.toArray.map fun (c, n) => Json.mkObj [
        ("constructor", c.componentsRev.head!.toString), ("code", toJson n)]))]))]

/-- Every file that the generator writes, with its text. -/
unsafe def outputs (env : Environment) : IO (List (System.FilePath × String)) := do
  let ctx : Core.Context := { fileName := "<gen-bindings>", fileMap := default }
  let aliases ← readAliases env
  let imports ← readTypeImports env aliases
  let constants ← readConstants env
  -- An alias names only the aliases that its module defines before it.
  for (a, i) in aliases.zipIdx do
    let earlier := (aliases.take i).filter (·.pyModule == a.pyModule) |>.map (·.name)
    checkNames s!"alias {a.name}" earlier a.type
  let stubScope := aliases.map (·.name) ++ imports.map (·.stubName)
  let mut docs := []
  let mut methods := #[]
  for b in ← readBindings env do
    unless env.contains b.operation do
      throw (IO.userError s!"{b.method}: no declaration {b.operation}")
    -- The stub marks every parameter positional-only, which holds only without defaults or `*`.
    let (params, rest) := splitParameters (b.signature.toList.drop 1) 0 false []
    if params.contains '*' ∨ params.contains '=' then
      throw (IO.userError s!"{b.method}: a parameter with a default or `*` is not positional")
    -- Every parameter and the result carry a type, which ty would not ask for.
    let params := (splitTop ',' (String.ofList params)).filter (!·.isEmpty)
    let mut types := []
    for param in params do
      let some type := (param.splitOn ": ").tail.head?
        | throw (IO.userError s!"{b.method}: parameter {param} has no type")
      types := types ++ [type]
    let some result := ((String.ofList rest).splitOn "-> ").tail.head?
      | throw (IO.userError s!"{b.method}: the result has no type")
    for type in types ++ [result] do
      checkNames b.method stubScope type
    let some doc ← findDocString? env b.operation
      | throw (IO.userError s!"{b.method}: {b.operation} has no docstring")
    let mut codes := []
    for ty in b.errors do
      let (cs, _) ← ((ctorCodes ty).run' {} |>.toIO ctx { env })
      codes := codes ++ [(ty, cs)]
    docs := docs ++ [(b, doc)]
    methods := methods.push (methodJson b doc codes)
  let importJson := imports.toArray.map fun entry => Json.mkObj [
    ("module", entry.pyModule), ("name", entry.name), ("alias", entry.stubName)]
  let aliasJson := aliases.toArray.map fun a => Json.mkObj [
    ("module", a.pyModule), ("name", a.name), ("doc", a.doc), ("type", a.type)]
  let contract :=
    (Json.mkObj [("aliases", Json.arr aliasJson), ("type_imports", Json.arr importJson),
      ("constants", Json.arr (constants.toArray.map toJson)),
      ("methods", Json.arr methods)]).pretty ++ "\n"
  let modules := (aliasModules aliases).map fun m =>
    (modulePath m, aliasModuleText (aliases.filter (·.pyModule == m)))
  return [(docstringsPath, docstringsText docs), (contractPath, contract),
    (stubPath, stubText docs aliases imports constants)] ++ modules

unsafe def run (args : List String) : IO UInt32 := do
  let check := args.contains "--check"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `EthLib.Exports }] {} (loadExts := true)
  let files ← outputs env
  let mut stale := false
  -- The linter leaves out every `_types.py` of the package, so each must be one that it writes.
  for path in ← System.FilePath.walkDir "bindings/python/ethlib" do
    if path.fileName == some "_types.py" ∧ !files.any (·.1 == path) then
      IO.eprintln s!"gen-bindings: {path} is not a module of aliases of the table"
      stale := true
  for (path, text) in files do
    let old ← if ← path.pathExists then IO.FS.readFile path else pure ""
    if old != text then
      if check then
        IO.eprintln s!"gen-bindings: {path} is stale; run `lake exe gen-bindings`"
        stale := true
      else
        if let some dir := path.parent then IO.FS.createDirAll dir
        IO.FS.writeFile path text
        IO.println s!"gen-bindings: wrote {path}"
  return if stale then 1 else 0

end GenBindings

unsafe def main (args : List String) : IO UInt32 := GenBindings.run args
