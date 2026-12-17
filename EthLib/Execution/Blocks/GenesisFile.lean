module

public import EthLib.Base.HexDigits
public import EthLib.Execution.Blocks.Genesis
public import EthLib.Execution.State.Alloc
public import Lean.Data.Json

/-!
# `Blocks.GenesisFile`

The genesis block of a chain, read from the JSON file that starts the chain.

The file gives the fields of the genesis header that the chain chooses, and the allocation.

The allocation maps each address to its balance, nonce, code and storage.

The file also holds the configuration of the chain, which this reader leaves out.
-/

@[expose] public section

namespace EthLib.Execution.Blocks.GenesisFile

open Lean (Json)
open EthLib.Base
open EthLib.Execution.State (AllocEntry ofAllocEntries StateInputError)

/-- Why a genesis file cannot be read. -/
inductive Error where
  /-- The file is not a JSON object. -/
  | fileNotObject
  /-- The value of the field `field` is not a JSON object. -/
  | notObject (field : String)
  /-- The required field `field` is missing. -/
  | missing (field : String)
  /-- The value of the field `field` does not read, for the reason `reason`. -/
  | invalid (field : String) (reason : String)
  /-- The accounts of the allocation do not make a state. -/
  | alloc (e : StateInputError)

/-- A message for a rejection, phrased for someone reading a Python traceback. -/
def Error.message : Error → String
  | .fileNotObject => "the genesis file is not a JSON object"
  | .notObject field => s!"{field}: not a JSON object"
  | .missing field => s!"{field}: missing"
  | .invalid field reason => s!"{field}: {reason}"
  | .alloc e => s!"alloc: {e.message}"

/-- The hex digits of a string after its `0x` or `0X` marker, or none without the marker. -/
def hexDigits? (s : String) : Option (List Char) :=
  match s.toList with
  | '0' :: 'x' :: digits | '0' :: 'X' :: digits => some digits
  | _ => none

/-- The bytes that an even number of hex digits write, two per byte, in either case. -/
def bytesOfDigits (field : String) (digits : List Char) : Except Error ByteArray :=
  if digits.length % 2 ≠ 0 then throw (.invalid field "odd number of hex digits")
  else match hexBytes? digits with
    | some bytes => pure bytes
    | none => throw (.invalid field "not a hex digit")

/-- A number, as hex digits after `0x`, as decimal digits, or as a JSON natural number.

Either case of hex digit counts, and leading zeros are allowed.

The empty string is 0. -/
def readNat (field : String) : Json → Except Error Nat
  | .str s =>
    match hexDigits? s with
    -- A hex number has at least one digit, each in either case.
    | some digits =>
      match digits.mapM fun c => (hexValue? c).map UInt8.toNat with
      | some values => if values.isEmpty then throw (.invalid field "no hex digits")
        else pure (ofHexDigits values)
      | none => throw (.invalid field "not a hex digit")
    -- Without the marker, the string is a decimal number.
    | none =>
      let digits := s.toList
      if !digits.all Char.isDigit then throw (.invalid field "not a number")
      else pure (digits.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0)
  | .num n =>
    -- A JSON number counts only when it is a natural number.
    if n.exponent = 0 ∧ 0 ≤ n.mantissa then pure n.mantissa.toNat
    else throw (.invalid field "not a natural number")
  | _ => throw (.invalid field "not a number")

/-- A number below `2^bits`. -/
def readBounded (field : String) (bits : Nat) (j : Json) : Except Error Nat := do
  let n ← readNat field j
  if n < 2 ^ bits then pure n else throw (.invalid field s!"not below 2^{bits}")

/-- A word, below `2^256`. -/
def readWord (field : String) (j : Json) : Except Error U256 :=
  return BitVec.ofNat 256 (← readBounded field 256 j)

/-- A byte string: hex digits after `0x`, two per byte, in either case.

The empty string has no bytes. -/
def readBytes (field : String) : Json → Except Error ByteArray
  | .str "" => pure .empty
  | .str s =>
    match hexDigits? s with
    | some digits => bytesOfDigits field digits
    | none => throw (.invalid field "no 0x marker")
  | _ => throw (.invalid field "not a string")

/-- A byte string of exactly `n` bytes. -/
def readFixed (field : String) (n : Nat) (j : Json) : Except Error (Vector UInt8 n) := do
  exactBytes n (← readBytes field j) fun size => .invalid field s!"{size} bytes, not {n}"

/-- A number below `2^(8 n)`, as its `n` bytes, the most significant first. -/
def readPadded (field : String) (n : Nat) (j : Json) : Except Error (Vector UInt8 n) := do
  let value ← readBounded field (8 * n) j
  -- The number fits in `n` bytes, so its big-endian form writes it exactly.
  return ByteOrder.toBE n value

/-- An address: 20 bytes in hex, with or without the `0x` marker. -/
def readAddress (field key : String) : Except Error Address := do
  let bytes ← bytesOfDigits field ((hexDigits? key).getD key.toList)
  exactBytes 20 bytes fun size => .invalid field s!"{size} bytes, not 20"

/-- A key or a word of the storage: at most 32 bytes in hex, with or without `0x`.

The bytes fill the end of the 32 bytes, so the string is a big-endian number. -/
def readSlot (field : String) : Json → Except Error (Vector UInt8 32)
  | .str s => do
    let digits := (hexDigits? s).getD s.toList
    if digits.length > 64 then throw (.invalid field "more than 32 bytes")
    let bytes ← bytesOfDigits field digits
    -- The zeros before the bytes make 32 bytes.
    exactBytes 32 (⟨.replicate (32 - bytes.size) 0⟩ ++ bytes) fun size =>
      .invalid field s!"{size} bytes, not 32"
  | _ => throw (.invalid field "not a string")

/-- The value of a field that may be missing or null. -/
def optional (j : Json) (field : String) : Option Json :=
  match j.getObjVal? field with
  | .ok .null => none
  | .ok v => some v
  | .error _ => none

/-- The value of a required field. -/
def required (j : Json) (field : String) : Except Error Json :=
  (optional j field).elim (throw (.missing field)) pure

/-- One account of the allocation, at the address that its key writes.

A missing balance, nonce, code or storage is 0, 0, no code or no storage. -/
def readAccount (key : String) (account : Json) : Except Error AllocEntry := do
  let field (name : String) := s!"alloc.{key}.{name}"
  let address ← readAddress s!"alloc.{key}" key
  let balance ← (optional account "balance").elim (pure 0) (readWord (field "balance"))
  let nonce ← (optional account "nonce").elim (pure 0) (readBounded (field "nonce") 64)
  let code ← (optional account "code").elim (pure .empty) (readBytes (field "code"))
  -- Each slot is two strings in hex: its key, then its word.
  let storage ← match optional account "storage" with
    | none => pure []
    | some (.obj slots) => slots.toList.mapM fun (slot, value) => do
        return (← readSlot (field s!"storage.{slot}") (.str slot),
          U256.fromBeBytes (← readSlot (field s!"storage.{slot}") value))
    | some _ => throw (.notObject (field "storage"))
  return ⟨address, nonce, balance, code, storage⟩

/-- One account of the allocation, from its key and its value, which must be an object. -/
def readAllocEntry : String × Json → Except Error AllocEntry
  | (key, account@(.obj _)) => readAccount key account
  | (key, _) => throw (.notObject s!"alloc.{key}")

/-- The state that the allocation of a genesis file holds. -/
def readAlloc (alloc : Json) : Except Error State.State := do
  match alloc with
  | .obj accounts => (ofAllocEntries (← accounts.toList.mapM readAllocEntry)).mapError .alloc
  | _ => throw (.notObject "alloc")

/-- Check that a field of the genesis header, when the file gives it, is 0. -/
def readZero (file : Json) (field : String) : Except Error Unit := do
  if let some j := optional file field then
    if (← readNat field j) ≠ 0 then throw (.invalid field "not 0 at genesis")

/-- The fields of the genesis header that a genesis file chooses.

Only the difficulty and the gas limit are required.

A missing base fee is the initial base fee of EIP-1559, and every other missing field is 0.

The number, the gas used, the blob gas used and the parent hash are 0 at genesis. -/
def readParams (file : Json) : Except Error GenesisParams := do
  -- The number, the gas used and the blob gas used of a genesis header are 0.
  readZero file "number"
  readZero file "gasUsed"
  readZero file "blobGasUsed"
  -- The genesis block has no parent, so its parent hash is 0.
  if let some j := optional file "parentHash" then
    if (← readFixed "parentHash" 32 j) ≠ 0 then throw (.invalid "parentHash" "not 0 at genesis")
  -- The mix hash is spelled `mixHash` or `mixhash`.
  let mixHash := (optional file "mixHash").orElse fun _ => optional file "mixhash"
  return {
    coinbase := ← (optional file "coinbase").elim (pure 0) (readFixed "coinbase" 20)
    difficulty := ← readBounded "difficulty" 256 (← required file "difficulty")
    gasLimit := ← readBounded "gasLimit" 64 (← required file "gasLimit")
    timestamp := ← (optional file "timestamp").elim (pure 0)
      fun j => return BitVec.ofNat 256 (← readBounded "timestamp" 64 j)
    extraData := ← (optional file "extraData").elim (pure .empty) (readBytes "extraData")
    prevRandao := ← mixHash.elim (pure 0) (readFixed "mixHash" 32)
    -- The nonce is a number of at most 8 bytes, which fills the 8 bytes of the header.
    nonce := ← (optional file "nonce").elim (pure 0) (readPadded "nonce" 8)
    baseFeePerGas := ← (optional file "baseFeePerGas").elim (pure INITIAL_BASE_FEE)
      (readBounded "baseFeePerGas" 256)
    excessBlobGas := ← (optional file "excessBlobGas").elim (pure 0)
      fun j => return (← readBounded "excessBlobGas" 64 j).toUInt64
    slotNumber := ← (optional file "slotNumber").elim (pure 0)
      fun j => return (← readBounded "slotNumber" 64 j).toUInt64 }

/-- The fields of the genesis header and the allocation that a genesis file gives. -/
def read (file : Json) : Except Error (GenesisParams × State.State) := do
  let .obj _ := file | throw .fileNotObject
  return (← readParams file, ← readAlloc (← required file "alloc"))

end EthLib.Execution.Blocks.GenesisFile
