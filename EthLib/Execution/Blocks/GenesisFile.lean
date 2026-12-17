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

The fork times and the blob schedules of the same file are read with the chain configuration.
-/

@[expose] public section

namespace EthLib.Execution.Blocks.GenesisFile

open Lean (Json)
open EthLib.Base
open EthLib.Execution.State (Entry ofEntries StateInputError)

/-- Why a genesis file cannot be read. -/
inductive Error where
  /-- The file, or the value of the field `field`, is not a JSON object. -/
  | notObject (field : String)
  /-- The required field `field` is missing. -/
  | missing (field : String)
  /-- The value of the field `field` does not read, for the reason `reason`. -/
  | invalid (field : String) (reason : String)
  /-- The accounts of the allocation do not make a state. -/
  | alloc (e : StateInputError)

/-- A message for a rejection, phrased for someone reading a Python traceback. -/
def Error.message : Error → String
  | .notObject "" => "the genesis file is not a JSON object"
  | .notObject field => s!"{field}: not a JSON object"
  | .missing field => s!"{field}: missing"
  | .invalid field reason => s!"{field}: {reason}"
  | .alloc e => s!"alloc: {e.message}"

/-- The hex digits of a string after its `0x` marker, or none without the marker. -/
def hexDigits? (s : String) : Option (List Char) :=
  match s.toList with
  | '0' :: 'x' :: digits => some digits
  | _ => none

/-- A number, as hex digits after `0x`, as decimal digits, or as a JSON natural number.

Either case of hex digit counts, and leading zeros are allowed. -/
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
      if digits.isEmpty || !digits.all Char.isDigit then throw (.invalid field "not a number")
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

/-- A byte string: hex digits after `0x`, two per byte, in either case. -/
def readBytes (field : String) : Json → Except Error ByteArray
  | .str s =>
    match hexDigits? s with
    | some digits =>
      match hexBytes? digits with
      | some bytes => pure bytes
      | none => throw (.invalid field "not an even number of hex digits")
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
def readAccount (key : String) (account : Json) : Except Error Entry := do
  let field (name : String) := s!"alloc.{key}.{name}"
  -- The key is the address, as 20 bytes in hex.
  let address ← readFixed s!"alloc.{key}" 20 (.str key)
  let balance ← (optional account "balance").elim (pure 0) (readWord (field "balance"))
  let nonce ← (optional account "nonce").elim (pure 0) (readBounded (field "nonce") 64)
  let code ← (optional account "code").elim (pure .empty) (readBytes (field "code"))
  -- Each key of the storage is a number below `2^256`, as its 32 bytes.
  let storage ← match optional account "storage" with
    | none => pure []
    | some (.obj slots) => slots.toList.mapM fun (slot, value) => do
        return (← readPadded (field s!"storage.{slot}") 32 (.str slot),
          ← readWord (field s!"storage.{slot}") value)
    | some _ => throw (.notObject (field "storage"))
  return ⟨address, nonce, balance, code, storage⟩

/-- One account of the allocation, from its key and its value, which must be an object. -/
def readAllocEntry : String × Json → Except Error Entry
  | (key, account@(.obj _)) => readAccount key account
  | (key, _) => throw (.notObject s!"alloc.{key}")

/-- The state that the allocation of a genesis file holds. -/
def readAlloc (alloc : Json) : Except Error State.State := do
  match alloc with
  | .obj accounts => (ofEntries (← accounts.toList.mapM readAllocEntry)).mapError .alloc
  | _ => throw (.notObject "alloc")

/-- The fields of the genesis header that a genesis file chooses.

The beneficiary and the mix hash are 0 when missing, as are the later optional fields. -/
def readParams (file : Json) : Except Error GenesisParams := do
  -- The mix hash is spelled `mixHash` or `mixhash`.
  let mixHash := (optional file "mixHash").orElse fun _ => optional file "mixhash"
  return {
    coinbase := ← (optional file "coinbase").elim (pure 0) (readFixed "coinbase" 20)
    difficulty := ← readNat "difficulty" (← required file "difficulty")
    gasLimit := ← readNat "gasLimit" (← required file "gasLimit")
    timestamp := ← readWord "timestamp" (← required file "timestamp")
    extraData := ← readBytes "extraData" (← required file "extraData")
    prevRandao := ← mixHash.elim (pure 0) (readFixed "mixHash" 32)
    -- The nonce is a number of at most 8 bytes, which fills the 8 bytes of the header.
    nonce := ← readPadded "nonce" 8 (← required file "nonce")
    baseFeePerGas := ← (optional file "baseFeePerGas").elim (pure INITIAL_BASE_FEE)
      (readNat "baseFeePerGas")
    excessBlobGas := ← (optional file "excessBlobGas").elim (pure 0)
      fun j => return (← readBounded "excessBlobGas" 64 j).toUInt64 }

/-- The fields of the genesis header and the allocation that a genesis file gives. -/
def read (file : Json) : Except Error (GenesisParams × State.State) := do
  let .obj _ := file | throw (.notObject "")
  return (← readParams file, ← readAlloc (← required file "alloc"))

end EthLib.Execution.Blocks.GenesisFile
