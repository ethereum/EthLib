import Lean

/-!
Extract what the site shows of each module, from the files that `lake build` writes.

It elaborates nothing, so one process covers every module.

Run it from the repository root, as `site/build.sh` does.
-/

open Lean Meta

namespace Extract

/-- The axioms that Lean declares.

An imported theorem without its proof is an axiom too. -/
def realAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound, ``sorryAx, `Lean.ofReduceBool, `Lean.trustCompiler]

/-- The kind of a constant, as the site names it. -/
def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "def"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .axiomInfo info => if realAxioms.contains info.name then "axiom" else "theorem"

/-- The doc comment of a constant, or null. -/
def docJson (env : Environment) (name : Name) : IO Json := do
  return match ← findDocString? env name with
    | some d => Json.str d
    | none => Json.null

/-- Run a metaprogram on the imported environment. -/
def runMeta (env : Environment) (x : MetaM α) : IO α :=
  (x.run' : CoreM α).toIO' { fileName := "<extract>", fileMap := default } { env }

/-- The signature of a constant, as a hover shows it. -/
def signature (env : Environment) (name : Name) : IO String :=
  runMeta env do return (← PrettyPrinter.ppSignature name).fmt.pretty 100

/-- A declaration of the module, with what a reader of its statement needs. -/
def declJson (env : Environment) (name : Name) : IO Json := do
  let some ci := env.find? name | return Json.null
  let axioms ← (collectAxioms name : CoreM _).toIO' { fileName := "", fileMap := default } { env }
  return Json.mkObj [
    ("name", toString name),
    ("kind", if Meta.isInstanceCore env name then "instance" else kindOf ci),
    ("doc", ← docJson env name),
    ("axioms", Json.arr (axioms.map (Json.str ∘ toString))),
    -- The constants of the statement say which definitions the theorem is about.
    ("typeConsts", Json.arr (ci.type.getUsedConstants.map (Json.str ∘ toString)))]

/-- What a hover on a referenced constant shows. -/
def symbolJson (env : Environment) (name : Name) : IO Json := do
  let some ci := env.find? name | return Json.null
  let mod := (env.getModuleIdxFor? name).bind (env.header.moduleNames[·]?)
  return Json.mkObj [("kind", kindOf ci), ("signature", ← signature env name),
    ("doc", ← docJson env name), ("module", (mod.map toString).getD "")]

/-- The source of a module, its declarations, its references and what each reference names. -/
def moduleJson (env : Environment) (mod : Name) : IO Json := do
  let path := System.mkFilePath (mod.components.map toString) |>.addExtension "lean"
  let ileanPath := System.FilePath.mk ".lake/build/lib/lean" / path |>.withExtension "ilean"
  -- The `.ilean` file holds the range of each declaration and the position of each reference.
  let ilean ← IO.ofExcept <| Json.parse (← IO.FS.readFile ileanPath)
  let decls := (ilean.getObjValD "decls").getObj?.toOption.getD {}
  let refs := ilean.getObjValD "references"
  let mut out := #[]
  for (name, _) in decls.toArray do
    out := out.push (← declJson env name.toName)
  -- Every constant the module refers to, for the hovers and the links.
  let mut symbols : Array (String × Json) := #[]
  for (key, _) in (refs.getObj?.toOption.getD {}).toArray do
    let some ident := (Json.parse key).toOption | continue
    let some n := (ident.getObjValD "c" |>.getObjValD "n").getStr?.toOption | continue
    symbols := symbols.push (n, ← symbolJson env n.toName)
  return Json.mkObj [("module", toString mod), ("path", path.toString),
    ("source", ← IO.FS.readFile path), ("ilean", ilean),
    ("decls", Json.arr out), ("symbols", Json.mkObj symbols.toList)]

end Extract

/-- A module that the site shows: under the prefix, and not a binding export. -/
def shown (pre : Name) (mod : Name) : Bool :=
  pre.isPrefixOf mod && !mod.components.contains `Exports

/-- Write one JSON file per module under the prefix, among the imports of the roots. -/
unsafe def main (args : List String) : IO UInt32 := do
  let outDir :: pre :: roots := args
    | IO.eprintln "usage: Extract <out dir> <module prefix> <root module> ..."; return 1
  initSearchPath (← findSysroot)
  enableInitializersExecution
  -- The private level keeps the proofs, which the axioms and the cited lemmas need.
  let env ← importModules (roots.toArray.map ({ module := ·.toName })) {} (trustLevel := 1024)
    (loadExts := true) (level := .private)
  IO.FS.createDirAll outDir
  -- Every module that the roots import, so that a new file needs no list to change.
  let mods := env.header.moduleNames.filter (shown pre.toName)
  for mod in mods do
    let json ← Extract.moduleJson env mod
    IO.FS.writeFile (System.FilePath.mk outDir / s!"{mod}.json") json.compress
  IO.eprintln s!"extracted {mods.size} modules"
  return 0
