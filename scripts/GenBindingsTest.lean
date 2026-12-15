import GenBindings

/-!
Test C constructor tags and result readers against Lean types.

Run with `lake build GenBindingsTest`.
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
private def rejects {α : Type} (reason : String) (action : MetaM α) : MetaM Unit := do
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
  -- The cases are listed in the reverse of their declaration order.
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

abbrev Result (α : Type) := Except (UInt32 × String) α

@[export eth_test_length]
def lengthExport (data : ByteArray) : Result UInt64 := pure data.size.toUInt64

@[export eth_test_buffer]
def bufferExport (data : ByteArray) : Result ByteArray := pure data

run_meta do
  let size := ("eth_test_length", "except_into_pyint")
  let buffer := ("eth_test_buffer", "except_into_buffer")
  checkReaders [size, buffer]
  -- Each symbol still reaches a reader if the two are swapped.
  rejects "but except_into_buffer expects" (checkReaders [(size.1, buffer.2)])
  rejects "but except_into_pyint expects" (checkReaders [(buffer.1, size.2)])
  rejects "no uses of Lean exports" (checkReaders [])
  rejects "no known C result reader" (checkReaders [(buffer.1, "")])
  rejects "no Lean export" (checkReaders [("eth_test_absent", size.2)])

run_meta do
  let result (value : Name) := mkApp (mkConst ``Result) (mkConst value)
  for reader in ["except_into_flag", "except_into_pybool"] do
    checkReader "flag" reader (result ``Bool)
    checkReader "flag" reader (result ``UInt8)
    rejects s!"but {reader} expects" (checkReader "flag" reader (result ``UInt64))
  -- A signed word and an unsigned one have the same width.
  rejects "but except_into_pyint expects" (checkReader "word" "except_into_pyint" (result ``Int64))
  -- A total export has no success field to read.
  rejects "but except_into_pybytes expects"
    (checkReader "digest" "except_into_pybytes" (mkConst ``ByteArray))
  -- A different error type is wrong even when the success type agrees.
  let other := mkApp2 (mkConst ``Except [0, 0]) (mkConst ``String) (mkConst ``UInt64)
  rejects "but except_into_pyint expects" (checkReader "word" "except_into_pyint" other)

end GenBindingsTest
