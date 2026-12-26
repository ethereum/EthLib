import Lean

/-!
Extract the declarations of the site from the files that `lake build` writes.

It elaborates nothing, so one process covers every module.

It writes two files of JSON lines:

* `decls.jsonl`, one line per declaration of a shown module;
* `symbols.jsonl`, one line per constant that a shown module refers to.

Run it from the repository root, as `site/build.sh` does.
-/

open Lean Meta

namespace Extract

/-- The axioms that a constant depends on.

The `.olean` file of each module records the axioms of its declarations, so no proof is read. -/
def axiomsOf (env : Environment) (name : Name) : IO (Array Name) :=
  (collectAxioms name : CoreM _).toIO' { fileName := "<extract>", fileMap := default } { env }

/-- Run a metaprogram on the imported environment. -/
def runMeta (env : Environment) (x : MetaM α) : IO α :=
  (x.run' : CoreM α).toIO' { fileName := "<extract>", fileMap := default } { env }

/-- The kind of a definition: an instance, a field, a type, a function or a constant.

A definition whose type is a sort, such as `Slot : Type`, is a type.

A definition with no argument, such as a bound of the specification, is a constant. -/
def definitionKind (env : Environment) (name : Name) (ci : ConstantInfo) : String :=
  if Meta.isInstanceCore env name then "instance"
  else if (env.getProjectionFnInfo? name).isSome then "field"
  else if ci.type.getForallBody.isSort then "type"
  else if ci.type.isForall then "def"
  else "constant"

/-- The kind of a constant, as the site names it.

Without its body, an imported theorem or a definition that its module does not expose is an axiom.

Only a real axiom depends on itself, and only a theorem states a proposition. -/
def kindOf (env : Environment) (name : Name) (ci : ConstantInfo) : IO String := do
  match ci with
  | .axiomInfo _ =>
    if (← axiomsOf env name).contains name then return "axiom"
    if ← runMeta env (Meta.isProp ci.type) then return "theorem"
    return definitionKind env name ci
  | .thmInfo _ => return "theorem"
  | .defnInfo _ => return definitionKind env name ci
  | .inductInfo info => return if isStructure env info.name then "structure" else "inductive"
  | .ctorInfo _ => return "constructor"
  | .recInfo _ => return "recursor"
  | .opaqueInfo _ => return "opaque"
  | .quotInfo _ => return "quot"

/-- The doc comment of a constant, or null. -/
def docJson (env : Environment) (name : Name) : IO Json := do
  return match ← findDocString? env name with
    | some d => Json.str d
    | none => Json.null

/-- The first paragraph of the doc comment of a constant, or null, for a hover. -/
def hoverDocJson (env : Environment) (name : Name) : IO Json := do
  return match ← findDocString? env name with
    | some d => Json.str ((d.trimAscii.toString.splitOn "\n\n").headD "")
    | none => Json.null

/-- The signature of a constant, as a hover shows it. -/
def signature (env : Environment) (name : Name) : IO String :=
  runMeta env do return (← PrettyPrinter.ppSignature name).fmt.pretty 100

/-- The module that declares a constant, or the empty string. -/
def moduleOf (env : Environment) (name : Name) : String :=
  ((env.getModuleIdxFor? name).bind (env.header.moduleNames[·]?)).map toString |>.getD ""

/-- The namespaces of the types of metaprograms: macros, elaborators, parsers and simprocs. -/
def metaNamespaces : List Name :=
  [`Lean.Meta, `Lean.Elab, `Lean.Macro, `Lean.Parser, `Lean.PrettyPrinter, `Lean.ParserDescr,
    `Lean.TrailingParserDescr, `Lean.Syntax]

/-- A metaprogram, or a declaration that Lean generates, which the specification does not state. -/
def isTooling (name : Name) (ci : ConstantInfo) : Bool :=
  name.isInternalDetail ||
    match ci.type.getForallBody.getAppFn.constName? with
    | some head => metaNamespaces.any (·.isPrefixOf head)
    | none => false

/-- A constant of EthLib. -/
def isEthLib (name : Name) : Bool :=
  (`EthLib).isPrefixOf name

/-- The function that an instance field holds, when it is a named function and not a term. -/
def fieldFunction? (cls : Name) (field : Name) (inst : Expr) : MetaM (Option Name) := do
  let env ← getEnv
  let some proj := getProjFnForField? env cls field | return none
  let some info := env.getProjectionFnInfo? proj | return none
  -- The parameters of the class come from the instance, which the projection takes last.
  let app ← mkAppOptM proj ((Array.replicate info.numParams none).push (some inst))
  let some value ← unfoldProjInst? app | return none
  -- Only the variables of the instance may follow it, such as the fork of a header.
  let value := value.eta
  let .const f _ := value.getAppFn | return none
  return if value.getAppArgs.all (·.isFVar) then some f else none

/-- Each constant that printed code names, as `[start, end, constant]` in its text. -/
partial def constRefs (infos : PrettyPrinter.InfoPerPos) (code : Widget.TaggedText (Nat × Nat)) :
    Array Json :=
  (go code 0 #[]).2
where
  /-- The end of a piece of code that starts at an index, and the references up to it. -/
  go : Widget.TaggedText (Nat × Nat) → Nat → Array Json → Nat × Array Json
    | .text s, start, out => (start + s.length, out)
    | .append parts, start, out => parts.foldl (fun (pos, out) part => go part pos out) (start, out)
    | .tag (n, _) part, start, out =>
      let (stop, out) := go part start out
      -- A name is a piece of text alone under its tag, whose term is the constant or applies it.
      match part, infos.get? n with
      | .text s, some (.ofTermInfo info) =>
        match info.expr.getAppFn with
        | .const c _ =>
          if c.toString == s || c.toString.endsWith ("." ++ s) then
            (stop, out.push (Json.arr #[start, stop, toString c]))
          else (stop, out)
        | _ => (stop, out)
      | _, _ => (stop, out)

/-- What an instance of a class of laws proves, or null for any other declaration. -/
def lawsJson (env : Environment) (name : Name) (ci : ConstantInfo) : IO Json := do
  unless Meta.isInstanceCore env name do return Json.null
  runMeta env <| forallTelescopeReducing ci.type fun xs body => do
    -- Such a class is a proposition whose fields are its laws.
    let .const cls us := body.getAppFn | return Json.null
    unless isStructure env cls && (← isProp body) do return Json.null
    let args := body.getAppArgs
    let mut covers : Array Name := #[]
    let mut classes := #[cls]
    for arg in args do
      -- It covers each type and instance that it is applied to.
      if let .const head _ := arg.getAppFn then
        if isEthLib head && !covers.contains head then covers := covers.push head
      let some data ← isClass? (← inferType arg) | continue
      unless isStructure env data do continue
      classes := classes.push data
      -- It also covers each named function that a field of such an instance holds.
      for field in getStructureFields env data do
        if let some f ← fieldFunction? data field arg then
          if isEthLib f && !covers.contains f then covers := covers.push f
    -- The namespaces of the classes open, so that their fields print short.
    let opens := (classes.toList.map (OpenDecl.simple ·.getPrefix [])).eraseDups
    let inst := mkAppN (.const name (ci.levelParams.map Level.param)) xs
    let mut laws := #[]
    for field in getStructureFields env cls do
      let some proj := getProjFnForField? env cls field | continue
      let law ← instantiateMVars (← inferType (mkAppN (.const proj us) (args.push inst)))
      -- Each covered field becomes its function, so the law speaks of that function.
      let law ← Meta.transform law (post := fun e => do
        if let some r ← unfoldProjInst? e then
          if r.getAppFn.constName?.any covers.contains then return .done r
        return .continue)
      -- Each function prints by its name, not as a field, and gets a tag, so that its name links.
      let options (o : Options) := pp.fieldNotation.set (pp.tagAppFns.set o true) false
      let statement ← withOptions options <|
        withTheReader Core.Context
          (fun c => { c with currNamespace := name.getPrefix, openDecls := opens })
          (ppExprWithInfos law)
      -- The name of the law, then its statement, on the next lines if it is long.
      let code := Widget.TaggedText.prettyTagged
        (f!"{field} :" ++ (Format.line ++ statement.fmt).nest 2).group 0 100
      laws := laws.push <| Json.mkObj [
        ("doc", ← docJson env proj),
        ("statement", code.stripTags),
        ("refs", Json.arr (constRefs statement.infos code))]
    return Json.mkObj [
      ("class", toString cls),
      ("doc", ← docJson env cls),
      ("covers", Json.arr (covers.map (Json.str ∘ toString))),
      ("laws", Json.arr laws)]

/-- One declaration of a shown module, with what a reader of its statement needs. -/
def declJson (env : Environment) (mod : Name) (name : Name) : IO (Option Json) := do
  let some ci := env.find? name | return none
  if isTooling name ci then return none
  -- The constants of EthLib in the statement say which definitions a theorem is about.

  -- Those of its conclusion come first.
  let conclusion := ci.type.getForallBody.getUsedConstants.filter isEthLib
  let others := (ci.type.getUsedConstants.filter isEthLib).filter (!conclusion.contains ·)
  return some <| Json.mkObj [
    ("name", toString name),
    ("module", toString mod),
    ("kind", ← kindOf env name ci),
    ("private", isPrivateName name),
    ("doc", ← docJson env name),
    ("axioms", Json.arr ((← axiomsOf env name).map (Json.str ∘ toString))),
    ("typeConsts", Json.arr ((conclusion ++ others).map (Json.str ∘ toString))),
    ("conclusion", conclusion.size),
    ("laws", ← lawsJson env name ci)]

/-- What a hover on a referenced constant shows. -/
def symbolJson (env : Environment) (name : Name) : IO (Option Json) := do
  let some ci := env.find? name | return none
  return some <| Json.mkObj [
    ("name", toString name),
    ("kind", ← kindOf env name ci),
    ("signature", ← signature env name),
    ("doc", ← hoverDocJson env name),
    ("module", moduleOf env name)]

/-- The `.ilean` file of a module, which `lake build` writes beside its `.olean` file. -/
def ileanPath (mod : Name) : System.FilePath :=
  System.FilePath.mk ".lake/build/lib/lean" / System.mkFilePath (mod.components.map toString)
    |>.addExtension "ilean"

/-- The declarations of a module, and the constants that it refers to, from its `.ilean` file. -/
def readIlean (mod : Name) : IO (Array Name × Array Name) := do
  let ilean ← Server.Ilean.load (ileanPath mod)
  -- Lean v4.37.0, Lean/Server/References.lean, `Ilean.version`; another module is stale.
  unless ilean.module == mod && ilean.version == 6 do
    throw <| IO.userError
      s!"{ileanPath mod} is version {ilean.version} of {ilean.module}, not version 6 of {mod}."
  let mut used := #[]
  for (ident, _) in ilean.references do
    if let .const _ name := ident then
      used := used.push name.toName
  return (ilean.decls.toArray.map (·.1.toName), used)

/-- Write each item of an array as one line, computed in parallel by chunks. -/
def writeLines (path : System.FilePath) (items : Array α) (f : α → IO (Option Json)) :
    IO Unit := do
  let chunk := 512
  let tasks ← (List.range ((items.size + chunk - 1) / chunk)).toArray.mapM fun i =>
    IO.asTask do
      let mut out := ""
      for item in items[i * chunk:(i + 1) * chunk] do
        if let some json ← f item then
          out := out ++ json.compress ++ "\n"
      return out
  IO.FS.withFile path .write fun h => do
    for t in tasks do
      h.putStr (← IO.ofExcept t.get)

end Extract

/-- A module that the site shows: under the prefix, and not a binding export. -/
def shown (pre : Name) (mod : Name) : Bool :=
  pre.isPrefixOf mod && !mod.components.contains `Exports

/-- Extract every module under the prefix, among the imports of the roots. -/
unsafe def main (args : List String) : IO UInt32 := do
  let outDir :: pre :: roots := args
    | IO.eprintln "usage: Extract <out dir> <module prefix> <root module> ..."; return 1
  initSearchPath (← findSysroot)
  enableInitializersExecution
  -- The server level loads the doc comments, and no proof.

  -- Each `.olean` file records the axioms of its theorems.
  let env ← importModules (roots.toArray.map ({ module := ·.toName })) {} (trustLevel := 1024)
    (loadExts := true) (level := .server)
  IO.FS.createDirAll outDir
  -- Every module that the roots import, so that a new file needs no list to change.
  let mods := env.header.moduleNames.filter (shown pre.toName)
  let mut decls := #[]
  let mut used : Std.HashSet Name := {}
  for mod in mods do
    let (names, refs) ← Extract.readIlean mod
    decls := decls ++ names.map (mod, ·)
    -- A hover may show any declaration of the site, even one that no code refers to.
    used := (used.insertMany refs).insertMany names
  Extract.writeLines (System.FilePath.mk outDir / "decls.jsonl") decls
    fun (mod, name) => Extract.declJson env mod name
  Extract.writeLines (System.FilePath.mk outDir / "symbols.jsonl") used.toArray
    (Extract.symbolJson env)
  IO.FS.writeFile (System.FilePath.mk outDir / "modules.json")
    (Json.arr (mods.map (Json.str ∘ toString))).compress
  IO.eprintln s!"extracted {mods.size} modules, {decls.size} declarations, {used.size} symbols"
  return 0
