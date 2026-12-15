module

public meta import Lean.Elab.Deriving.Basic
public meta import Lean.Elab.Deriving.Util

/-!
# `Execution.ErrorFormat.Derive`

The handler that derives the form of an execution error in its message.

It writes the constructor named in full, then each explicit argument named after its field.

A nested error names itself in full, so it shows without a field name.

This module imports only the Lean toolchain, so it runs no specification code while it derives.
-/

public meta section

namespace EthLib.Execution.ErrorFormat.Derive

open Lean Elab Command Term Meta Deriving
open Lean.Parser.Term (bracketedBinderF)

/-- Whether a field holds a nested error, by its name: `error`, or `e` for short. -/
private def holdsError (field : Name) : Bool :=
  field == `error || field == `e

/-- Whether a type is an error type, by the name of its head: one that ends in `Error` or `Err`. -/
private def isErrorType (type : Expr) : MetaM Bool := do
  let some head := (← whnfR type).getAppFn.constName? | return false
  let some last := head.components.getLast? | return false
  let last := last.toString
  return (← isInductive head) && (last.endsWith "Error" || last.endsWith "Err")

/-- The cases of the message form of one type of a mutual block, one per constructor. -/
private def mkAlts (ctx : Deriving.Context) (indVal : InductiveVal) :
    TermElabM (Array (TSyntax ``Parser.Term.matchAlt)) := do
  let mut alts := #[]
  for ctorName in indVal.ctors do
    let ctorInfo ← getConstInfoCtor ctorName
    let alt ← forallTelescopeReducing ctorInfo.type fun xs _ => do
      -- An index of the type matches anything.
      let mut patterns : Array Term := #[]
      for _ in [:indVal.numIndices] do
        patterns := patterns.push (← `(_))
      let mut ctorArgs : Array Term := #[]
      let mut args : Array Term := #[]
      for h : i in [:xs.size] do
        let x := xs[i]
        if i < indVal.numParams then
          -- A parameter of the type matches anything in the pattern and shows in no message.
          ctorArgs := ctorArgs.push (← `(_))
          continue
        let a := mkIdent (← mkFreshUserName `a)
        ctorArgs := ctorArgs.push a
        unless (← x.fvarId!.getBinderInfo).isExplicit do
          continue
        let field ← x.fvarId!.getUserName
        let type ← inferType x
        if ← isProp type then
          throwError "a field of `{ctorName}` is a proof, which no message shows"
        if let some j := ctx.typeInfos.findIdx? (type.isAppOf ·.name) then
          -- An error of the block shows by its own form, in an argument position.
          args := args.push (← `($(mkIdent ctx.auxFunNames[j]!):ident $a:ident max_prec))
        else if holdsError field then
          unless ← isErrorType type do
            throwError "the field `{field}` of `{ctorName}` is named as a nested error, \
              but its type `{type}` is not an error type"
          -- A nested error names its own constructor in full, so it shows without a field name.
          args := args.push (← `(reprArg $a:ident))
        else
          if field.hasMacroScopes then
            throwError "a field of `{ctorName}` has no name to show in the message"
          args := args.push
            (← `($(mkCIdent `EthLib.Execution.namedArg) $(quote field.toString) $a:ident))
      patterns := patterns.push (← `(@$(mkIdent ctorName):ident $ctorArgs:term*))
      `(Parser.Term.matchAltExpr| | $[$patterns:term],* =>
          $(mkCIdent `EthLib.Execution.constructorFormat) $(quote ctorName.toString)
            [$args,*] prec)
    alts := alts.push alt
  return alts

/-- The definition of the message form of one type of the block. -/
private def mkAuxDef (ctx : Deriving.Context) (i : Nat) : TermElabM Command := do
  let indVal := ctx.typeInfos[i]!
  let header ← mkHeader ``Repr 1 indVal
  let binders := header.binders.push (← `(bracketedBinderF| (prec : Nat)))
  let discrs ← mkDiscrs header indVal
  let alts ← mkAlts ctx indVal
  let body ← `(match $[$discrs],* with $alts:matchAlt*)
  `(def $(mkIdent ctx.auxFunNames[i]!):ident $binders:bracketedBinder* : Std.Format := $body)

/-- The message forms of the types of a block, mutual or not, and the instance of the named type. -/
private def mkCommands (declName : Name) : TermElabM (Array Command) := do
  let ctx ← mkContext ``Repr "repr" declName
  -- An error inside a container of its own type needs a `partial` definition.
  --
  -- The kernel cannot unfold such a definition.
  if ctx.typeInfos.any (·.isNested) then
    throwError "the message form of `{declName}` cannot be derived: it is a nested type"
  let auxDefs ← (List.range ctx.typeInfos.size).toArray.mapM (mkAuxDef ctx)
  -- Types of a mutual block call each other's form, so their definitions are mutual too.
  let block ← if auxDefs.size == 1 then pure auxDefs[0]! else `(mutual $auxDefs:command* end)
  return #[block] ++ (← mkInstanceCmds ctx ``Repr #[declName])

/-- Derive the message form of each inductive type that the clause names. -/
private def handler (declNames : Array Name) : CommandElabM Bool := do
  unless ← declNames.allM isInductive do
    return false
  for declName in declNames do
    (← liftTermElabM (mkCommands declName)).forM elabCommand
  return true

initialize registerDerivingHandler `EthLib.Execution.ErrorRepr handler

end EthLib.Execution.ErrorFormat.Derive
