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

-- Stand-ins for two types of the library, which this test does not import.
inductive _root_.EthLib.Exports.PyValue where
  | none

inductive _root_.EthLib.Serialization.Rlp.Item where
  | bytes (data : ByteArray)

@[export eth_test_value]
def valueExport (value : EthLib.Exports.PyValue) : Result EthLib.Exports.PyValue := pure value

@[export eth_test_bytes_value]
def bytesValueExport (_ : ByteArray) : Result EthLib.Exports.PyValue := pure .none

@[export eth_test_pair_value]
def pairValueExport (value _ : EthLib.Exports.PyValue) : Result EthLib.Exports.PyValue :=
  pure value

@[export eth_test_digest]
def digestExport (data : ByteArray) : ByteArray := data

@[export eth_test_length]
def lengthExport (data : ByteArray) : Result UInt64 := pure data.size.toUInt64

@[export eth_test_buffer]
def bufferExport (data : ByteArray) : Result ByteArray := pure data

run_meta do
  let size := ("eth_test_length", "except_into_pyint")
  let buffer := ("eth_test_buffer", "except_into_buffer")
  checkReaders [size, buffer]
  -- Swapped readers are still known readers, so only the type can reject them.
  rejects "but except_into_buffer expects" (checkReaders [(size.1, buffer.2)])
  rejects "but except_into_pyint expects" (checkReaders [(buffer.1, size.2)])
  rejects "no uses of Lean exports" (checkReaders [])
  rejects "no known C result reader" (checkReaders [(buffer.1, "")])
  rejects "no Lean export" (checkReaders [("eth_test_absent", size.2)])
  -- The generic converter also needs the export to take one Python value.
  checkReaders [("eth_test_value", "call_pyvalue_export")]
  rejects "but call_pyvalue_export passes one"
    (checkReaders [("eth_test_bytes_value", "call_pyvalue_export")])
  rejects "but call_pyvalue_export passes one"
    (checkReaders [("eth_test_pair_value", "call_pyvalue_export")])
  -- A total export may meet a reader that the check does not know, but a fallible one may not.
  checkReaders [("eth_test_digest", ""), ("eth_test_digest", "lean_dec"),
    ("eth_test_digest", "lean_sarray_size")]
  rejects "no known C result reader" (checkReaders [(buffer.1, "lean_dec")])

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
  -- Each other reader of a result rejects a value of another type.
  for reader in ["except_into_pybytes", "except_into_buffer", "except_into_pyitem",
      "except_into_pyvalue", "call_pyvalue_export"] do
    rejects s!"but {reader} expects" (checkReader "word" reader (result ``UInt64))
  checkReader "item" "except_into_pyitem" (result `EthLib.Serialization.Rlp.Item)
  checkReader "value" "except_into_pyvalue" (result `EthLib.Exports.PyValue)
  -- The readers of a total export take its value, not a result.
  for reader in ["pybytes_of_bytearray", "lean_sarray_cptr", "lean_sarray_size"] do
    checkReader "digest" reader (mkConst ``ByteArray)
    rejects s!"but {reader} expects" (checkReader "digest" reader (result ``ByteArray))
  checkReader "hex" "lean_string_cstr" (mkConst ``String)
  rejects "but lean_string_cstr expects"
    (checkReader "hex" "lean_string_cstr" (mkConst ``ByteArray))
  -- A different error type is wrong even when the success type agrees.
  let other := mkApp2 (mkConst ``Except [0, 0]) (mkConst ``String) (mkConst ``UInt64)
  rejects "but except_into_pyint expects" (checkReader "word" "except_into_pyint" other)

end GenBindingsTest
