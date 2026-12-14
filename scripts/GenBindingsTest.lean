import GenBindings

/-!
Test the C constructor tags against the compiler's layout of small types.

Run with `lake env lean scripts/GenBindingsTest.lean` after building `gen-bindings`.
-/

open Lean Meta GenBindings

namespace GenBindingsTest

inductive Value where
  | entry (key : String) (value : Nat)
  | empty

inductive Counter where
  | count (n : UInt32)
  | empty

structure Wrapper where
  name : String

inductive Color where
  | red
  | blue

/-- Check that generation stops for the expected reason. -/
private def rejects (reason : String) (action : MetaM String) : MetaM Unit := do
  try
    let _ ← action
  catch e =>
    unless (← e.toMessageData.toString).contains reason do throw e
    return
  throwError "expected generation to fail with {reason}"

run_meta do
  let value := mkConst ``Value
  let entry := (`entry, #[mkConst ``String, mkConst ``Nat])
  let empty := (`empty, #[])
  -- The converter lists the cases in the reverse of their declaration order.
  let tags ← constructorTags value "TEST" [empty, entry]
  unless tags.contains "TEST_ENTRY = 0," && tags.contains "TEST_EMPTY = 1," do
    throwError "wrong tags in {tags}"
  rejects "2 constructors" (constructorTags value "TEST" [entry])
  rejects "does not handle" (constructorTags value "TEST" [entry, (`other, #[])])
  -- Swapping two object fields leaves their runtime sizes unchanged.
  rejects "but C expects" (constructorTags value "TEST" [empty, (`entry, entry.2.reverse)])
  -- A scalar field has the right Lean type here, but C expects an object slot.
  rejects "object fields" (constructorTags (mkConst ``Counter) "TEST"
    [empty, (`count, #[mkConst ``UInt32])])
  -- At run time, a wrapper is its field and an enumeration is a number.
  rejects "no constructor objects" (constructorTags (mkConst ``Wrapper) "TEST"
    [(`mk, #[mkConst ``String])])
  rejects "no constructor objects" (constructorTags (mkConst ``Color) "TEST"
    [(`red, #[]), (`blue, #[])])

end GenBindingsTest
