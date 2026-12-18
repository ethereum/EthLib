import Lean

/-!
# `NamedFields`

Lists the anonymous constructors `⟨…⟩` that build an EthLib structure in a Lean file.

`scripts/check_named_fields.py` runs it on the files that a change adds such a constructor to.
-/

open Lean Elab Meta

namespace NamedFields

/-- A range of positions in the source. -/
abbrev Range := String.Pos.Raw × String.Pos.Raw

/-- Whether a position lies in a range. -/
def Range.holds (range : Range) (pos : String.Pos.Raw) : Bool :=
  range.1 ≤ pos && pos < range.2

/-- The range of a piece of syntax, if it has one. -/
def rangeOf (stx : Syntax) : Option Range := do
  let first ← stx.getPos? (canonicalOnly := true)
  let last ← stx.getTailPos? (canonicalOnly := true)
  return (first, last)

/-- The ranges of the patterns of a command, where an anonymous constructor matches a value. -/
partial def patterns (stx : Syntax) (found : Array Range) : Array Range := Id.run do
  let mut found := found
  let kind := stx.getKind
  -- The argument of each kind that holds a pattern.
  let index? : Option Nat :=
    if kind == ``Parser.Term.matchAlt then some 1
    else if kind == ``Parser.Term.basicFun || kind == ``Parser.Term.letPatDecl ||
        kind == ``Parser.Term.doPatDecl || kind == ``Parser.Term.doIfLetPure ||
        kind == ``Parser.Term.doIfLetBind then some 0
    else none
  if let some index := index? then
    if let some range := rangeOf (stx.getArg index) then
      found := found.push range
  for arg in stx.getArgs do
    found := patterns arg found
  return found

/-- A declaration of a command: its range, its kind, and the range of its proof if a theorem. -/
structure Decl where
  /-- The range of the declaration. -/
  range : Option Range
  /-- The kind of the declaration, such as `definition` or `theorem`. -/
  kind : String
  /-- The proof of a theorem. -/
  proof? : Option Range

/-- The declarations of a command, each with its kind. -/
partial def declarations (cmd : Syntax) : Array Decl :=
  -- `set_option … in` wraps the command.
  if cmd.getKind == ``Parser.Command.in then declarations (cmd.getArg 2)
  -- A `mutual` block holds several declarations.
  else if cmd.getKind == ``Parser.Command.mutual then
    (cmd.getArg 1).getArgs.flatMap declarations
  else if cmd.getKind == ``Parser.Command.declaration then
    let decl := cmd.getArg 1
    if decl.getKind == ``Parser.Command.theorem then
      #[{ range := rangeOf cmd, kind := "theorem", proof? := rangeOf (decl.getArg 3) }]
    else
      let kind := decl.getKind.componentsRev.head!.toString
      #[{ range := rangeOf cmd, kind, proof? := none }]
  else #[{ range := rangeOf cmd, kind := cmd.getKind.toString, proof? := none }]

/-- Whether EthLib or the file itself declares a name. -/
def inScope (env : Environment) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | some idx => (env.header.moduleNames[idx.toNat]!).getRoot == `EthLib
  | none => true

/-- The explicit fields of a structure: its name, whether it is a proof, and its dependence. -/
structure Field where
  /-- The name of the field. -/
  name : Name
  /-- Whether the field holds a proof. -/
  proof : Bool
  /-- Whether the type of a later field mentions this one. -/
  depended : Bool

/-- The explicit arguments of the constructor of a structure, after its parameters. -/
def fieldsOf (structName : Name) : MetaM (Array Field) := do
  let env ← getEnv
  let ctor := getStructureCtor env structName
  forallTelescope ctor.type fun args _ => do
    let mut out := #[]
    for k in [ctor.numParams:args.size] do
      let arg := args[k]!
      let decl ← arg.fvarId!.getDecl
      unless decl.binderInfo == .default do continue
      let proof ← isProp decl.type
      let later ← (args.extract (k + 1) args.size).anyM fun next => do
        return (← next.fvarId!.getDecl).type.containsFVar arg.fvarId!
      out := out.push { name := decl.userName, proof, depended := later }
    return out

/-- What the check reads of one command: its declarations and its patterns. -/
structure Place where
  /-- The declarations of the command. -/
  decls : Array Decl
  /-- The patterns of the command. -/
  patterns : Array Range

/-- The context of an anonymous constructor: a pattern, a proof or the place that builds a value. -/
def context (place : Place) (underTactic underProof : Bool) (pos : String.Pos.Raw) : String :=
  let decl? := place.decls.find? fun decl => (decl.range.map (·.holds pos)).getD false
  if place.patterns.any (·.holds pos) then "pattern"
  else if underTactic then "tactic"
  else if underProof then "proof"
  else match decl? with
    | none => "unknown"
    | some decl =>
      if (decl.proof?.map (·.holds pos)).getD false then "proof"
      else if decl.kind == "theorem" then "statement"
      else decl.kind

/-- One output line: the place, the structure, its fields and the source text, tab separated. -/
def row (map : FileMap) (pos tail : String.Pos.Raw) (context : String) (structName : Name)
    (isClass : Bool) (fields : Array Field) (text : String) : String :=
  let first := map.toPosition pos
  let last := map.toPosition tail
  let names := ",".intercalate (fields.map (·.name.toString)).toList
  let proofs := ",".intercalate (fields.filter (·.proof) |>.map (·.name.toString)).toList
  let depended := ",".intercalate (fields.filter (·.depended) |>.map (·.name.toString)).toList
  -- Each space, control or line separator becomes one space, so that the row stays one line.
  let text := String.map (fun c => if c.isWhitespace || c.toNat < 32 || c.toNat == 0x85 ||
    c.toNat == 0x2028 || c.toNat == 0x2029 then ' ' else c) text
  "\t".intercalate [toString first.line, toString first.column, toString last.line, context,
    toString structName, toString isClass, names, proofs, depended, text]

/-- Whether a term is a proof: whether its type is a proposition. -/
def isProof (ctx : ContextInfo) (term : TermInfo) : IO Bool :=
  ctx.runMetaM term.lctx do
    try isProp (← instantiateMVars (← inferType term.expr)) catch _ => pure false

/-- Whether a piece of syntax holds an anonymous constructor below its root. -/
def holdsConstructor (stx : Syntax) : Bool :=
  stx.getArgs.any fun arg => (arg.find? (·.getKind == ``Parser.Term.anonymousCtor)).isSome

/-- Adds the anonymous constructors of a tree of information to `out`, with their context. -/
partial def visit (map : FileMap) (place : Place) (out : IO.Ref (Array String)) :
    Option ContextInfo → Bool → Bool → InfoTree → IO Unit
  | ctx?, underTactic, underProof, .context inner tree =>
    visit map place out (inner.mergeIntoOuter? ctx?) underTactic underProof tree
  | ctx?, underTactic, underProof, .node info children => do
    let underTactic := underTactic || info matches .ofTacticInfo _
    let mut underProof := underProof
    if let (.ofTermInfo term, some ctx) := (info, ctx?) then
      -- A proof term inside a definition, such as `lt_of_le ⟨1, 2⟩ h`, can keep `⟨…⟩`.
      if !underTactic && !underProof && holdsConstructor term.stx then
        underProof ← isProof ctx term
      if term.stx.getKind == ``Parser.Term.anonymousCtor then
        if let some (pos, tail) := rangeOf term.stx then
          let found ← ctx.runMetaM term.lctx do
            let type ← instantiateMVars (← inferType term.expr)
            -- A proof, such as `⟨a, b⟩ : p ∧ q`, builds no structure.
            if ← (try isProp type catch _ => pure true) then return none
            let some name := (← whnfR type).getAppFn.constName? | return none
            let env ← getEnv
            unless isStructure env name && inScope env name do return none
            return some (name, isClass env name, ← fieldsOf name)
          if let some (name, isClass, fields) := found then
            let text := term.stx.unsetTrailing.reprint.getD ""
            let context := context place underTactic underProof pos
            out.modify (·.push (row map pos tail context name isClass fields
              text.trimAscii.toString))
    for child in children do
      visit map place out (info.updateContext? ctx?) underTactic underProof child
  | _, _, _, .hole _ => pure ()

/-- Elaborates a file as module `moduleName`, and prints its anonymous constructors. -/
unsafe def runFile (path : String) (moduleName : Name) : IO UInt32 := do
  let input ← IO.FS.readFile path
  let inputCtx := Parser.mkInputContext input path
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header {} messages inputCtx (mainModule := moduleName)
  if messages.hasErrors then
    for message in messages.toList do IO.eprintln (← message.toString)
    return 1
  let commandState := Command.mkState (env.setMainModule moduleName) messages {}
  let commandState := { commandState with infoState.enabled := true }
  let state ← IO.processCommands inputCtx parserState commandState
  let errors := state.commandState.messages.toList.filter (·.severity == .error)
  unless errors.isEmpty do
    for message in errors do IO.eprintln (← message.toString)
    return 1
  let out ← IO.mkRef #[]
  for tree in state.commandState.infoState.trees do
    let cmd := match tree with
      | .context _ (.node (.ofCommandInfo info) _) => info.stx
      | .node (.ofCommandInfo info) _ => info.stx
      | _ => .missing
    let place := { decls := declarations cmd, patterns := patterns cmd #[] }
    visit inputCtx.fileMap place out none false false tree
  for line in ← out.get do IO.println s!"{path}\t{line}"
  return 0

/-- Reads pairs of a file and its module name, and lists the constructors of each file. -/
unsafe def run (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let rec go : List String → IO UInt32
    | path :: moduleName :: rest => do
      let code ← runFile path moduleName.toName
      if code != 0 then return code
      go rest
    | [] => return 0
    | [_] => do
      IO.eprintln "usage: named-fields FILE MODULE [FILE MODULE ...]"
      return 2
  go args

end NamedFields

unsafe def main (args : List String) : IO UInt32 := NamedFields.run args
