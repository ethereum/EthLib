module

public import Std.Data.HashMap

/-!
# Sites that the accessor check counts, and constructs that it must skip

Each definition names, in its doc comment, the entry that the check reports for it.
-/

@[expose] public section

namespace CheckAccessorsTest.Spec

/-- `GetElem?.getElem!`, once. -/
def first (xs : Array Nat) : Nat := xs[0]!

/-- No entry: a `meta` definition runs only while a module elaborates. -/
meta def metaFirst (xs : Array Nat) : Nat := xs[0]!

/-- `ByteArray.get!` and `ByteArray.set!`, once each. -/
def bump (b : ByteArray) : ByteArray := b.set! 0 (b.get! 0 + 1)

/-- `Array.back!`, once. -/
def last (xs : Array Nat) : Nat := xs.back!

/-- `panic!` elaborates to `panicWithPosWithDecl`, once. -/
def nonzero (n : Nat) : Nat := if n = 0 then panic! "zero" else n

/-- Two sites of one accessor in one declaration: `GetElem?.getElem!`, twice. -/
def twice (xs : Array Nat) : Nat := xs[0]! + xs[1]!

/-- `GetElem?.getElem!`, once.

The condition is copied into the instance that decides it, an argument the check does not search. -/
def cond (xs : Array Nat) : Nat := if xs[0]! ≠ 0 then 1 else 2

/-- `GetElem?.getElem!`, once.

The kernel's copy of the recursion holds the site.

The check reports it under the name of this definition. -/
def sumFirsts : List (Array Nat) → Nat
  | [] => 0
  | xs :: rest => xs[0]! + sumFirsts rest

/-- The proof makes Lean generate the equation lemmas of the recursion above.

They repeat its site, and the check skips them, so this theorem adds no entry. -/
theorem sumFirsts_cons (xs : Array Nat) (rest : List (Array Nat)) :
    sumFirsts (xs :: rest) = sumFirsts [xs] + sumFirsts rest := by
  simp [sumFirsts]

/-- A theorem is searched in its statement: `GetElem?.getElem!`, once.

Its proof computes nothing, so it is not searched. -/
theorem first_eq (xs : Array Nat) : first xs = xs[0]! := rfl

/-- A site in a hypothesis of a statement: `GetElem?.getElem!`, once. -/
theorem first_of_zero (xs : Array Nat) (h : xs[0]! = 0) : first xs = 0 := h

/-- A site in a proof only is not searched, so this theorem has no entry. -/
theorem inProof (xs : Array Nat) : True := (fun _ => trivial) xs[0]!

/-- A site in a local definition: `GetElem?.getElem!`, once. -/
def withLet (xs : Array Nat) : Nat :=
  let a := xs[0]!
  a + a

/-- `ByteArray.get!`, once.

The site is in the type, and Lean copies it into the value as an explicit argument.

The check counts the larger of the two counts, not their sum. -/
def isOne (b : ByteArray) : Decidable (b.get! 0 = 1) := decEq _ _

/-- A wrapper whose name has no `!`: `GetElem?.getElem!`, once, here. -/
def at0 (xs : Array Nat) : Nat := xs[0]!

/-- The callers of a wrapper are not counted, so this declaration has no entry. -/
def useAt0 (xs : Array Nat) : Nat := at0 xs + at0 xs

/-- A read in range by its type is no site, so this declaration has no entry. -/
def safe (xs : Array Nat) (h : 0 < xs.size) : Nat := xs[0]

/-- An explicit index default: `Array.getD`, once. -/
def withDefault (xs : Array Nat) : Nat := xs.getD 0 0

/-- An index read with a default: `Option.getD`, once. -/
def readOrZero (xs : Array Nat) : Nat := xs[0]?.getD 0

/-- An index read of bytes with a default: `Option.getD`, once. -/
def byteOrZero (b : ByteArray) : UInt8 := b[0]?.getD 0

/-- A row of a table: a name for a sequence. -/
abbrev Row := Array Nat

/-- An index read of a named sequence: `Option.getD`, once. -/
def cellOrZero (r : Row) : Nat := r[0]?.getD 0

/-- A read of an end with a default: `Option.getD`, once. -/
def headOrZero (xs : List Nat) : Nat := xs.head?.getD 0

/-- An explicit default of an end: `List.headD`, once. -/
def headOrOne (xs : List Nat) : Nat := xs.headD 1

/-- A write that changes nothing past the end: `Array.setIfInBounds`, once. -/
def setFirst (xs : Array Nat) : Array Nat := xs.setIfInBounds 0 1

/-- Another write that changes nothing past the end: `Array.modify`, once. -/
def bumpFirst (xs : Array Nat) : Array Nat := xs.modify 0 (· + 1)

/-- An index read through `Option.map`, with a default: `Option.getD`, once. -/
def nextOrZero (xs : Array Nat) : Nat := (xs[0]?.map (· + 1)).getD 0

/-- An index read through `Option.bind`, with a default: `Option.getD`, once. -/
def keptOrZero (xs : Array Nat) : Nat :=
  (xs[0]?.bind fun n => if n = 0 then none else some n).getD 0

/-- The default of a key absent from a map reads no index, so this has no entry. -/
def mapOrZero (m : Std.HashMap Nat Nat) : Nat := m[0]?.getD 0

/-- The default of a key absent from a list of pairs reads no index, so this has no entry. -/
def lookupOrZero (xs : List (Nat × Nat)) : Nat := (xs.lookup 0).getD 0

/-- The default of an optional value reads no index, so this declaration has no entry. -/
def orZero (o : Option Nat) : Nat := o.getD 0

/-- A string that spells `xs[0]!` is no site, so this declaration has no entry. -/
def spelled : String := "xs[0]!"

/-- A private definition is found, and reported under its name without the private prefix. -/
private def hidden (xs : Array Nat) : Nat := xs[0]!

end CheckAccessorsTest.Spec
