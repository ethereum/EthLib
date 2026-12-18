import Lean

/-!
Generate the binding contract from Lean.

For each method of the Python extension, it reads the docstring of the operation that it exposes.

It also reads the code of each constructor of the error types that the method can raise.

It writes C constructor tags and docstrings, the contract as JSON and the extension's type stub.

It also writes the modules of the Python type aliases and records, which the stub imports.

With `--check`, it writes nothing, rejects stale files and checks C readers against export types.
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

/-- A table of methods, read from its compiled Lean data. -/
unsafe def readBindings (env : Environment) (table : Name) : IO (List Binding) := do
  let data ← IO.ofExcept <| env.evalConst
    (List (String × String × String × List String × Option String)) {} table
  return data.map fun (m, op, sig, errs, cls) =>
    { method := m, operation := op.toName, signature := sig, errors := errs.map (·.toName),
      errorClass := cls }

/-- What a generated Python type stands for: a type, or the fields of a `TypedDict`.

A record may name the Lean structure whose fields, in snake case, are its keys. -/
inductive Body where
  | alias (type : String)
  | record (fields : List (String × String)) (source : Option Name)

/-- One Python type that the generator writes, as the Lean table of bindings gives it. -/
structure PyType where
  pyModule : String
  name : String
  doc : String
  body : Body

/-- The Python types that a generated type names: its aliased type, or the types of its fields. -/
def PyType.types (t : PyType) : List String :=
  match t.body with
  | .alias type => [type]
  | .record fields _ => fields.map (·.2)

/-- Whether a string is a Python identifier made of ASCII letters, digits and underscores. -/
def isIdentifier (s : String) : Bool :=
  match s.toList with
  | c :: rest => (c.isAlpha ∨ c == '_') ∧ rest.all fun c => c.isAlphanum ∨ c == '_'
  | [] => false

/-- The generated types, read from the compiled Lean table; two types never share a name.

Every module of types is named `_types`, so the check can find a generated module left over. -/
unsafe def readTypes (env : Environment) : IO (List PyType) := do
  let data ← IO.ofExcept <| env.evalConst
    (List (String × String × String × (String ⊕ (List (String × String) × Option Name)))) {}
    `EthLib.Exports.pythonTypesData
  let types := data.map fun (m, n, d, b) =>
    { pyModule := m, name := n, doc := d,
      body := match b with
        | .inl type => .alias type
        | .inr (fields, source) => .record fields source }
  -- The snake case of a field name, as `derive_py` writes the keys of a structure.
  let snakeCase ← IO.ofExcept <| env.evalConst (String → String) {} `EthLib.Exports.snakeCase
  for t in types do
    if (types.filter (·.name == t.name)).length > 1 then
      throw (IO.userError s!"type {t.name} is defined twice")
    unless t.pyModule.endsWith "._types" do
      throw (IO.userError s!"type {t.name}: module {t.pyModule} is not named _types")
    let .record fields source := t.body | continue
    -- The doc of a record is its docstring, one line that needs no escape.
    if t.doc.any fun c => c == '\n' ∨ c == '"' ∨ c == '\\' then
      throw (IO.userError s!"record {t.name}: its doc is not one line of plain text")
    let keys := fields.map (·.1)
    for key in keys do
      unless isIdentifier key ∧ (keys.filter (· == key)).length == 1 do
        throw (IO.userError s!"record {t.name}: key {key} is not a distinct identifier")
    let some structName := source | continue
    -- `derive_py` defines `toPyValue`, which writes the structure as a dict of its fields.
    unless isStructure env structName ∧ env.contains (structName ++ `toPyValue) do
      throw (IO.userError s!"record {t.name}: {structName} is not a structure with derive_py")
    let expected := (getStructureFieldsFlattened env structName
      (includeSubobjectFields := false)).toList.map (snakeCase ·.toString)
    unless keys == expected do
      throw (IO.userError s!"record {t.name}: keys {keys} are not the fields {expected}")
  return types

/-- The module constants of the extension, read from the compiled Lean table. -/
unsafe def readConstants (env : Environment) : IO (List String) :=
  IO.ofExcept <| env.evalConst (List String) {} `EthLib.Exports.pythonConstants

/-- A shared Python type, imported under a distinct name in the native stub. -/
structure TypeImport where
  pyModule : String
  name : String
  stubName : String

/-- Read shared types and reject names which would shadow another stub import. -/
unsafe def readTypeImports (env : Environment) (types : List PyType) : IO (List TypeImport) := do
  let data ← IO.ofExcept <| env.evalConst (List (String × String × String)) {}
    `EthLib.Exports.pythonTypeImportsData
  let imports := data.map fun (m, n, s) => { pyModule := m, name := n, stubName := s }
  for entry in imports do
    if (imports.filter (·.stubName == entry.stubName)).length > 1 ∨
        types.any (·.name == entry.stubName) then
      throw (IO.userError s!"stub type {entry.stubName} is imported twice")
  return imports

/-- The file of a Python module of the package, relative to the repository root. -/
def modulePath (pyModule : String) : System.FilePath :=
  "bindings/python" / (("/".intercalate (pyModule.splitOn ".")) ++ ".py")

/-- The identifiers of a Python type, in order, outside the quotes of a `Literal` value.

A word that starts with a digit is an integer `Literal` value, not an identifier. -/
def identifiers (type : String) : List String :=
  let (words, last, _) := type.foldl (init := (([] : List String), "", false))
    fun (words, word, quoted) c =>
      if c == '\'' then (words, word, !quoted)
      else if quoted then (words, word, quoted)
      else if c.isAlphanum ∨ c == '_' then (words, word.push c, quoted)
      else if word.isEmpty then (words, word, quoted) else (word :: words, "", quoted)
  (if last.isEmpty then words else last :: words).reverse.filter fun word =>
    !(word.front.isDigit)

/-- The names that a Python type may use besides the types and the imports in its scope. -/
def builtinNames : List String :=
  ["None", "bool", "bytes", "dict", "float", "int", "list", "object", "str", "tuple", "Any",
    "Literal"]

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

/-- The columns of a line of the package, as its formatter and its linter count them. -/
def lineWidth : Nat := 100

/-- The head and the contents of a subscript `X[...]`, when a type is one. -/
def subscript? (type : String) : Option (String × String) :=
  if (unionMembers type).length == 1 ∧ type.endsWith "]" then
    match type.splitOn "[" with
    | head :: _ :: _ =>
      some (head, ((type.drop (head.length + 1)).dropEnd 1).toString)
    | _ => none
  else none

/-- The lines of a type between a prefix and a suffix, wrapped as the formatter wraps them. -/
partial def typeLines (indent : Nat) (pre type post : String) (inBrackets : Bool) : List String :=
  let pad := "".pushn ' ' indent
  let line := pad ++ pre ++ pythonType type ++ post
  if line.length ≤ lineWidth then [line] else
  let members := unionMembers type
  -- A union breaks one member per line, in parentheses unless it is already inside brackets.
  if members.length ≥ 2 then
    let memberLines (indent : Nat) (pre post : String) :=
      members.zipIdx.flatMap fun (m, i) =>
        typeLines indent (if i == 0 then pre else "| ") m
          (if i + 1 == members.length then post else "") true
    if inBrackets then memberLines indent pre post
    else
      let inner := "".pushn ' ' (indent + 4) ++ pythonType type
      let body := if inner.length ≤ lineWidth then [inner] else memberLines (indent + 4) "" ""
      [pad ++ pre ++ "("] ++ body ++ [pad ++ ")" ++ post]
  else match subscript? type with
    -- A subscript breaks after its `[`, its contents on one line if they fit, else one per line.
    | some (head, contents) =>
      let inner := "".pushn ' ' (indent + 4) ++ pythonType contents
      let body := if inner.length ≤ lineWidth then [inner]
        else (splitTop ',' contents).flatMap fun item => typeLines (indent + 4) "" item "," true
      [pad ++ pre ++ head ++ "["] ++ body ++ [pad ++ "]" ++ post]
    | none => [line]

/-- The comment lines above a generated type, one line of its doc each. -/
def commentLines (doc : String) : List String :=
  (doc.splitOn "\n").map fun line => s!"# {line}"

/-- One generated type as Python code, the lines of its definition after a blank line.

A record is a `TypedDict` whose docstring is its doc; an alias has its doc as comments. -/
def typeText (t : PyType) : List String :=
  match t.body with
  | .alias type =>
    [""] ++ commentLines t.doc ++ typeLines 0 s!"{t.name}: TypeAlias = " type "" false
  | .record fields _ =>
    ["", "", s!"class {t.name}(TypedDict):", s!"    \"\"\"{t.doc}\"\"\"", ""] ++
      fields.flatMap fun (key, type) => typeLines 4 s!"{key}: " type "" false

/-- The text of one module of generated types; it fails on a line wider than the package allows. -/
def typesModuleText (types : List PyType) : Except String String := do
  let typing := typingNames (types.flatMap (·.types)) ++
    (if types.any (·.body matches .alias _) then ["TypeAlias"] else []) ++
    (if types.any (·.body matches .record ..) then ["TypedDict"] else [])
  let mut lines := ["# Generated by `lake exe gen-bindings` from Lean.", "# Do not edit.",
    "\"\"\"The Python types that the bindings name.\"\"\"", "",
    s!"from typing import {", ".intercalate typing}"]
  let mut previous : Option PyType := none
  for t in types do
    -- The formatter puts two blank lines around a class, and one between two aliases.
    let text := typeText t
    let text := if previous.any (·.body matches .record ..) ∧ t.body matches .alias _ then
      "" :: text else text
    lines := lines ++ text
    previous := some t
  let names := (types.map (·.name)).mergeSort (· ≤ ·)
  let tail := if types.getLast?.any (·.body matches .record ..) then ["", ""] else [""]
  lines := lines ++ tail ++ ["__all__ = ["] ++ names.map (s!"    \"{·}\",") ++ ["]"]
  for line in lines do
    if line.length > lineWidth then
      throw s!"a generated line is wider than {lineWidth} columns: {line}"
  return "\n".intercalate lines ++ "\n"

/-- The modules of generated types, in the order of their first type. -/
def typeModules (types : List PyType) : List String :=
  types.foldl (fun acc t => if acc.contains t.pyModule then acc else acc ++ [t.pyModule]) []

/-- The files that the generator writes, relative to the repository root. -/
def docstringsPath : System.FilePath := "bindings/python/docstrings.h"
def contractPath : System.FilePath := "bindings/contract/contract.json"
def stubPath : System.FilePath := "bindings/python/ethlib/cryptography/_native.pyi"
def tagsPath : System.FilePath := "bindings/python/constructor_tags.h"

/-- The files of the module that only the tests use, which no wheel holds. -/
def testDocstringsPath : System.FilePath := "bindings/python/test_docstrings.h"
def testContractPath : System.FilePath := "bindings/contract/test_exports.json"
def testStubPath : System.FilePath := "bindings/python/ethlib/cryptography/_test_exports.pyi"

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

/-- The C tags of one inductive type, with the fields that its C converter expects.

The order of the cases here has no effect on the tags. -/
def constructorTags (type : Expr) (stem : String) (cases : List (Name × Array Expr)) :
    MetaM String := do
  let .const name levels := type.getAppFn | throwError "expected an inductive type, got {type}"
  let info ← getConstInfoInduct name
  unless info.ctors.length == cases.length do
    throwError "{name} has {info.ctors.length} constructors, but C handles {cases.length}"
  -- The compiler passes a one-field wrapper as its field and an enumeration as a number.
  let repr ← Compiler.LCNF.nameToImpureType name
  if (← Compiler.LCNF.hasTrivialImpureStructure? name).isSome ||
      !(repr == Compiler.LCNF.ImpureType.object || repr == Compiler.LCNF.ImpureType.tobject) then
    throwError "{name} has no constructor objects at run time"
  let mut text := s!"/* {name} */\nenum \{\n"
  for ctor in info.ctors do
    let some (short, fields) := cases.find? (fun c => name ++ c.1 == ctor)
      | throwError "C does not handle {ctor}"
    -- Specialize polymorphic constructors to check the order of the fields that C reads.
    let actual ← inferType (mkAppN (mkConst ctor levels) type.getAppArgs)
    let expected ← mkArrowN fields type
    unless ← isDefEq actual expected do
      throwError "{ctor} has type {actual}, but C expects {expected}"
    -- The compiler uses this layout to emit C allocations and projections.
    let ⟨layout, slots⟩ ← Compiler.LCNF.getCtorLayout ctor
    unless layout.size == fields.size && layout.usize == 0 && layout.ssize == 0 &&
        slots.size == fields.size do
      throwError "C expects {ctor} to hold {fields.size} object fields and nothing else"
    -- The count above implies this order today; the loop guards against a change of layout.
    for slot in slots, index in [:slots.size] do
      let valid := match slot with
        | .object i _ => i == index
        | _ => false
      unless valid do
        throwError "C expects field {index} of {ctor} in object slot {index}"
    text := text ++ s!"  {stem}_{short.toString.toUpper} = {layout.cidx},\n"
  return text ++ "};\n\n"

/-- The error code and message that C reads from every failed result. -/
def failureType : Expr := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``UInt32) (mkConst ``String)

/-- A fallible result whose success holds the given type. -/
def resultType (value : Expr) : Expr := mkApp2 (mkConst ``Except [0, 0]) failureType value

/-- Check the result type of a Lean export against the C function that reads it. -/
def checkReader (symbol reader : String) (actual : Expr) : MetaM Unit := do
  let result (value : Name) := resultType (mkConst value)
  let expected := match reader with
    | "except_into_pybytes" | "except_into_buffer" => [result ``ByteArray]
    | "except_into_pyint" => [result ``UInt64]
    -- Except boxes a Bool and a UInt8 alike, so lean_unbox reads either as a byte.
    | "except_into_pybool" | "except_into_flag" => [result ``Bool, result ``UInt8]
    | "except_into_pyitem" => [result `EthLib.Serialization.Rlp.Item]
    | "except_into_pyvalue" | "call_pyvalue_export" | "call_pyvalue_export_pq" =>
      [result `EthLib.Exports.PyValue]
    -- These read the value of a total export directly.
    | "pybytes_of_bytearray" | "lean_sarray_cptr" | "lean_sarray_size" => [mkConst ``ByteArray]
    | "lean_string_cstr" => [mkConst ``String]
    | _ => []
  if expected.isEmpty then
    -- An unknown use of a fallible export fails, and one of a total export is not followed.
    if (← whnf actual).isAppOf ``Except then
      let use := if reader.isEmpty then "a use the check cannot follow" else reader
      throwError "{symbol} returns {actual}, but C passes it to {use}, no known C result reader"
    return
  unless ← expected.anyM (isDefEq actual) do
    let choices := MessageData.joinSep (expected.map toMessageData) " or "
    throwError "{symbol} returns {actual}, but {reader} expects {choices}"

/-- Check each use of a C symbol against the declaration that exports it. -/
def checkReaders (uses : List (String × String)) : MetaM Unit := do
  let env ← getEnv
  -- A binding's operation gives its docstring and need not be the export.
  let mut symbols : Std.HashMap String Name := {}
  for (name, _) in env.constants.toList do
    if let some symbol := getExportNameFor? env name then
      if symbol.toString.startsWith "eth_" then
        if symbols.contains symbol.toString then
          throwError "more than one Lean export for C symbol {symbol}"
        symbols := symbols.insert symbol.toString name
  if uses.isEmpty then throwError "no uses of Lean exports found in C"
  for (symbol, reader) in uses do
    let some name := symbols[symbol]? | throwError "no Lean export for C symbol {symbol}"
    let info ← getConstInfo name
    forallTelescope info.type fun params actual => do
      -- The generic converter calls the export on one Python value.
      if reader == "call_pyvalue_export" then
        let value := mkConst `EthLib.Exports.PyValue
        unless params.size == 1 && (← isDefEq (← inferType params[0]!) value) do
          throwError "{symbol} has type {info.type}, but {reader} passes one {value}"
      -- The caller of the PQ exports passes the proof check, then one Python value.
      if reader == "call_pyvalue_export_pq" then
        let value := mkConst `EthLib.Exports.PyValue
        let check ← mkArrow value (mkConst ``Bool)
        unless params.size == 2 && (← isDefEq (← inferType params[0]!) check) &&
            (← isDefEq (← inferType params[1]!) value) do
          throwError "{symbol} has type {info.type}, but {reader} passes a check and one {value}"
      checkReader symbol reader actual

/-- Read each C use of an `eth_` name, with comments, literals and `extern` declarations removed. -/
def readCReaders : IO (List (String × String)) := do
  let text ← IO.Process.run { cmd := "uv", args := #["run", "--no-project", "--python", "3.12",
    "python", "scripts/binding_readers.py"] }
  IO.ofExcept (Json.parse text >>= fromJson?)

/-- The constructor tags of the values that the Python extension builds or inspects. -/
def constructorTagsText : MetaM String := do
  let value := mkConst `EthLib.Exports.PyValue
  let item := mkConst `EthLib.Serialization.Rlp.Item
  let bytes := mkConst ``ByteArray
  let string := mkConst ``String
  let array := mkApp (mkConst ``Array [0])
  let pair := mkApp2 (mkConst ``Prod [0, 0])
  let entry := pair string value
  let failure := failureType
  let items := mkApp (mkConst ``List [0]) item
  let result := resultType value
  unless ← isDefEq (mkApp (mkConst `EthLib.Exports.Result) value) result do
    throwError "C expects an export error to hold its code and then its message"
  let mut out := "/* Generated by `lake exe gen-bindings` from Lean. Do not edit. */\n"
  out := out ++ "#ifndef ETHLIB_CONSTRUCTOR_TAGS_H\n#define ETHLIB_CONSTRUCTOR_TAGS_H\n\n"
  out := out ++ (← constructorTags value "PV" [
    (`none, #[]), (`false, #[]), (`true, #[]), (`int, #[mkConst ``Nat]), (`bytes, #[bytes]),
    (`str, #[string]), (`list, #[array value]), (`tuple, #[array value]),
    (`dict, #[array entry]), (`failure, #[failure])])
  out := out ++ (← constructorTags item "ETH_RLP" [(`bytes, #[bytes]), (`list, #[items])])
  out := out ++ (← constructorTags items "ETH_LIST" [(`nil, #[]), (`cons, #[item, items])])
  out := out ++ (← constructorTags entry "ETH_PROD" [(`mk, #[string, value])])
  out := out ++ (← constructorTags result "ETH_EXCEPT" [(`error, #[failure]), (`ok, #[value])])
  return out ++ "#endif /* ETHLIB_CONSTRUCTOR_TAGS_H */\n"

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

/-- The text of a header of docstrings, such as `docstrings.h`, with its include guard. -/
def docstringsText (guard : String) (docs : List (Binding × String)) : String := Id.run do
  let mut out := "/* Generated by `lake exe gen-bindings` from Lean. Do not edit. */\n"
  out := out ++ s!"#ifndef {guard}\n#define {guard}\n\n"
  for (b, doc) in docs do
    out := out ++ s!"#define DOC_{b.method} \\\n  {cString (methodDoc b doc)}\n\n"
  out ++ s!"#endif /* {guard} */\n"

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

/-- How the C wrapper of a method reads its list arguments, by what a caller may pass. -/
inductive SequenceReader where
  /-- The generic converter, which reads a list or a tuple. -/
  | listOrTuple
  /-- `sequence_snapshot`, which copies any iterable; the signature says `Sequence`. -/
  | sequence
  /-- A parser that reads a `list` only. -/
  | list
  deriving BEq

/-- The name of a reader in the contract. -/
def SequenceReader.name : SequenceReader → String
  | .listOrTuple => "list_or_tuple"
  | .sequence => "sequence"
  | .list => "list"

/-- A parameter type of the converter, with each `list[T]` that a caller may give as a tuple too.

The converter reads a tuple wherever it reads a list, at any depth.

A `list` is invariant, so its branch keeps the element type as declared.

Only the tuple branch, which is covariant, widens its elements.

Under any other head, such as `dict`, the type stays as declared, since `dict` is invariant too. -/
partial def listOrTupleType (type : String) : String :=
  let members := unionMembers type
  if members.length ≥ 2 then " | ".intercalate (members.map listOrTupleType)
  else match subscript? type with
    | some ("list", contents) => s!"list[{contents}] | tuple[{listOrTupleType contents}, ...]"
    | some ("tuple", contents) =>
      s!"tuple[{", ".intercalate ((splitTop ',' contents).map listOrTupleType)}]"
    | _ => type

/-- The parameters of a signature, each a name and a type. -/
def parameterTypes (signature : String) : List String :=
  match signature.toList with
  | '(' :: chars =>
    (splitTop ',' (String.ofList (splitParameters chars 0 false []).1)).filterMap fun param =>
      match param.splitOn ": " with
      | _ :: type@(_ :: _) => some (": ".intercalate type)
      | _ => none
  | _ => []

/-- Whether a Python type names a generic type, such as `list[`. -/
def names (type head : String) : Bool := (type.splitOn s!"{head}[").length > 1

/-- A signature whose list parameters of the converter accept a tuple too. -/
def listOrTupleSignature (signature : String) : String :=
  match signature.toList with
  | '(' :: chars =>
    match splitParameters chars 0 false [] with
    | ([], _) => signature
    | (params, rest) =>
      let params := (splitTop ',' (String.ofList params)).map fun param =>
        match param.splitOn ": " with
        | name :: type@(_ :: _) => s!"{name}: {listOrTupleType (": ".intercalate type)}"
        | _ => param
      String.ofList ('(' :: (", ".intercalate params).toList ++ rest)
  | _ => signature

/-- How a method reads its list arguments, if it takes one, from its signature in the table.

A method that takes both a `Sequence` and a `list` mixes two readers, which the table never does. -/
def sequenceReader (listOnly : List String) (b : Binding) : Except String (Option SequenceReader) :=
  let types := parameterTypes b.signature
  let sequence := types.any (names · "Sequence")
  let list := types.any (names · "list")
  if sequence ∧ list then .error s!"{b.method}: both a Sequence and a list argument"
  else if sequence then .ok (some .sequence)
  else if !list then .ok none
  else if listOnly.contains b.method then .ok (some .list)
  else .ok (some .listOrTuple)

/-- The text of the type stub of the extension module. -/
def stubText (docs : List (Binding × String)) (types : List PyType)
    (imports : List TypeImport) (constants : List String) : String := Id.run do
  let mut out := "# Generated by `lake exe gen-bindings` from Lean.\n# Do not edit.\n\n"
  let names := typingNames (docs.map (·.1.signature))
  -- Only a constant needs `Final`.
  let names := (if constants.isEmpty then names else names.insert "Final").mergeSort (· ≤ ·)
  if docs.any fun (b, _) => (b.signature.splitOn "Sequence[").length > 1 then
    out := out ++ "from collections.abc import Sequence\n"
  unless names.isEmpty do
    out := out ++ s!"from typing import {", ".intercalate names}\n"
  for m in typeModules types do
    let names := (types.filter (·.pyModule == m)).map (·.name) |>.mergeSort (· ≤ ·)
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
  -- Two blank lines part the constants, if any, from the methods.
  let gap := if constants.isEmpty then "" else "\n\n"
  out ++ gap ++ "\n".intercalate methods

/-- The contract of one method, as JSON. -/
def methodJson (b : Binding) (reader : Option SequenceReader) (doc : String)
    (codes : List (Name × List (Name × Option Nat))) : Json :=
  Json.mkObj [
    ("method", b.method),
    ("operation", b.operation.toString),
    ("signature", b.signature),
    ("sequence_reader", match reader with | some r => toJson r.name | none => Json.null),
    ("summary", methodDoc b doc),
    ("docstring", doc.trimAscii.toString),
    ("error_class", match b.errorClass with | some c => toJson c | none => Json.null),
    ("errors", Json.arr (codes.toArray.map fun (ty, cs) => Json.mkObj [
      ("type", ty.toString),
      ("codes", Json.arr (cs.toArray.map fun (c, n) => Json.mkObj [
        ("constructor", c.componentsRev.head!.toString), ("code", toJson n)]))]))]

/-- Check each method of a table, and give its docstring and its entry of the contract. -/
unsafe def methodEntries (env : Environment) (listOnly stubScope : List String)
    (bindings : List Binding) : IO (List (Binding × String) × Array Json) := do
  let ctx : Core.Context := { fileName := "<gen-bindings>", fileMap := default }
  let mut docs := []
  let mut methods := #[]
  for b in bindings do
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
    -- The stub and the contract state each list argument as the C wrapper reads it.
    let reader ← IO.ofExcept ((sequenceReader listOnly b).mapError IO.userError)
    let b := if reader == some .listOrTuple then
      { b with signature := listOrTupleSignature b.signature } else b
    docs := docs ++ [(b, doc)]
    methods := methods.push (methodJson b reader doc codes)
  return (docs, methods)

/-- Every file that the generator writes, with its text. -/
unsafe def outputs (env : Environment) : IO (List (System.FilePath × String)) := do
  let ctx : Core.Context := { fileName := "<gen-bindings>", fileMap := default }
  let (tags, _) ← (constructorTagsText.run' {}).toIO ctx { env }
  let types ← readTypes env
  let imports ← readTypeImports env types
  let constants ← readConstants env
  -- A type names only the types that its module defines before it.
  for (t, i) in types.zipIdx do
    let earlier := (types.take i).filter (·.pyModule == t.pyModule) |>.map (·.name)
    for type in t.types do
      checkNames s!"type {t.name}" earlier type
  -- A signature may also name `Sequence`, which the stub imports when one does.
  let stubScope := "Sequence" :: types.map (·.name) ++ imports.map (·.stubName)
  let listOnly ← IO.ofExcept <| env.evalConst (List String) {} `EthLib.Exports.listOnlyMethods
  let bindings ← readBindings env `EthLib.Exports.bindingsData
  -- A method that reads a list only takes a list argument, so the entry is not stale.
  for name in listOnly do
    let takesList (b : Binding) : Bool :=
      b.method == name && (parameterTypes b.signature).any (names · "list")
    unless bindings.any takesList do
      throw (IO.userError s!"{name}: it reads a list only, but it takes no list argument")
  let (docs, methods) ← methodEntries env listOnly stubScope bindings
  let importJson := imports.toArray.map fun entry => Json.mkObj [
    ("module", entry.pyModule), ("name", entry.name), ("alias", entry.stubName)]
  let typeJson := types.toArray.map fun t => Json.mkObj <| [
    ("module", toJson t.pyModule), ("name", toJson t.name), ("doc", toJson t.doc)] ++
    match t.body with
    | .alias type => [("type", toJson type)]
    | .record fields source => [
      ("fields", Json.arr (fields.toArray.map fun (k, v) => Json.mkObj [("key", k), ("type", v)])),
      ("source", match source with | some n => toJson n.toString | none => Json.null)]
  let contract :=
    (Json.mkObj [("types", Json.arr typeJson), ("type_imports", Json.arr importJson),
      ("constants", Json.arr (constants.toArray.map toJson)),
      ("methods", Json.arr methods)]).pretty ++ "\n"
  let modules ← (typeModules types).mapM fun m => do
    let text ← IO.ofExcept ((typesModuleText (types.filter (·.pyModule == m))).mapError
      fun e => IO.userError s!"{m}: {e}")
    return (modulePath m, text)
  -- The module for the tests has a header, a contract and a stub of its own, outside the wheel.
  let testBindings ← readBindings env `EthLib.Engine.Exports.testBindingsData
  for b in testBindings do
    if bindings.any (·.method == b.method) then
      throw (IO.userError s!"{b.method}: a method of the tests is a method of the extension")
  let (testDocs, testMethods) ← methodEntries env listOnly stubScope testBindings
  -- The stub of that module imports only the types that its signatures name.
  let named (name : String) : Bool :=
    testDocs.any fun (b, _) => (identifiers b.signature).contains name
  let testContract := (Json.mkObj [("methods", Json.arr testMethods)]).pretty ++ "\n"
  return [(tagsPath, tags), (docstringsPath, docstringsText "ETHLIB_DOCSTRINGS_H" docs),
    (contractPath, contract),
    (stubPath, stubText docs types imports constants),
    (testDocstringsPath, docstringsText "ETHLIB_TEST_DOCSTRINGS_H" testDocs),
    (testContractPath, testContract),
    (testStubPath, stubText testDocs (types.filter (named ·.name))
      (imports.filter (named ·.stubName)) [])] ++ modules

unsafe def run (args : List String) : IO UInt32 := do
  let check := args.contains "--check"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  -- Load both roots of `LeanVMExports` separately, since `EthLib.Exports` imports neither.
  let env ← importModules #[{ module := `EthLib.Exports },
    { module := `EthLib.Engine.Exports.LeanVM }, { module := `EthLib.Engine.Exports.PyspecStark }]
    {} (loadExts := true)
  if check then
    let ctx : Core.Context := { fileName := "<gen-bindings>", fileMap := default }
    let _ ← ((checkReaders (← readCReaders)).run' {}).toIO ctx { env }
  let files ← outputs env
  let mut stale := false
  -- Every `_types.py` of the package is generated, so each must be one that it writes.
  for path in ← System.FilePath.walkDir "bindings/python/ethlib" do
    if path.fileName == some "_types.py" ∧ !files.any (·.1 == path) then
      IO.eprintln s!"gen-bindings: {path} is not a module of types of the table"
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
