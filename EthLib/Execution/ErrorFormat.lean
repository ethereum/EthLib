module

public import EthLib.Base.Hex
public import EthLib.Cryptography.Kzg.Types
public import EthLib.Execution.ErrorFormat.Derive

/-!
# `Execution.ErrorFormat`

The form of an execution error in its message: a constructor, named in full, and its arguments.

Each value an error carries has its name, so a reader can tell the numbers apart.

A hash, an address or a byte string shows in hex, as `0x` and two digits per byte.

Most error types derive this form, so it is written once, in the deriving handler.
-/

@[expose] public section

namespace EthLib.Execution

open EthLib.Base

/-- How a value that an error carries shows in its message. -/
class ErrorArg (α : Type) where
  /-- The value, in a form that reads in a message. -/
  format : α → Std.Format

/-- A value shows as Lean prints it, unless its type has a form of its own. -/
instance (priority := low) instErrorArgOfRepr {α : Type} [Repr α] : ErrorArg α :=
  ⟨fun a => repr a⟩

/-- A fixed run of bytes, such as a hash or an address, shows in hex. -/
instance instErrorArgVector {n : Nat} : ErrorArg (Vector UInt8 n) :=
  ⟨fun bytes => hexString bytes.toList⟩

/-- A byte string shows in hex. -/
instance instErrorArgByteArray : ErrorArg ByteArray :=
  ⟨fun bytes => hexString bytes.toList⟩

/-- A word shows as its number in decimal. -/
instance instErrorArgBitVec {n : Nat} : ErrorArg (BitVec n) :=
  ⟨fun word => repr word.toNat⟩

/-- A versioned hash shows its bytes in hex. -/
instance instErrorArgVersionedHash : ErrorArg Cryptography.Kzg.VersionedHash :=
  ⟨fun hash => ErrorArg.format hash.bytes⟩

/-- An optional value shows as `none`, or as `some` before the value. -/
instance instErrorArgOption {α : Type} [ErrorArg α] : ErrorArg (Option α) :=
  ⟨fun | none => "none" | some a => "some " ++ ErrorArg.format a⟩

/-- A named argument, `(name := value)`, as Lean writes one. -/
def namedArg {α : Type} [ErrorArg α] (name : String) (value : α) : Std.Format :=
  .text ("(" ++ name ++ " := ") ++ ErrorArg.format value ++ .text ")"

/-- A constructor, named in full, applied to its arguments, in Lean syntax. -/
def constructorFormat (name : String) (args : List Std.Format) (prec : Nat) : Std.Format :=
  let applied : Std.Format := .group (.nest 2 (args.foldl (fun f a => f ++ .line ++ a) name))
  -- An argument position puts the application in parentheses, as `Repr.addAppParen` does.
  if prec ≥ max_prec then .group (.nest 1 (.text "(" ++ applied ++ .text ")")) else applied

/-- A `Repr` whose form is that of an error message, for an inductive type to derive.

Each explicit argument shows by its field name.

A field named `error` or `e` holds a nested error, which names itself in full, so it shows alone.

So does an error of a type of the same block, such as the type itself. -/
abbrev ErrorRepr (α : Type) : Type := Repr α

end EthLib.Execution
