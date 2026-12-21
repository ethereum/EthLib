module

public import EthLib.Base.HexDigits
public import EthLib.Execution.Blocks.Genesis
public import EthLib.Execution.State.Alloc
public import Lean.Data.Json

/-!
# `Blocks.GenesisFile`

The fields of the genesis header and the genesis state, read from the JSON genesis file of a chain.

The allocation of the file maps each address to its balance, nonce, code and storage.

The reader leaves out the configuration of the chain and every key that it does not name.

No EIP fixes the format of the file; the reader accepts the forms that published genesis files use.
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
  /-- A field whose value is not a JSON object. -/
  | notObject (field : String)
  /-- A required field that is missing. -/
  | missing (field : String)
  /-- A field whose value does not read, with the reason. -/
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

/-- A number: hex digits after `0x` or `0X`, decimal digits, or a JSON number of natural value.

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
    --
    -- Its value is the mantissa over `10^exponent`, so `1.0` and `1e3` count.
    --
    -- A mantissa that `10^exponent` divides is 0 or at least `2^exponent`.
    --
    -- So a check of its bit length refuses a large exponent before any power is built.
    if n.mantissa < 0 then throw (.invalid field "not a natural number")
    else if n.mantissa = 0 then pure 0
    else if n.mantissa.toNat.log2 < n.exponent then throw (.invalid field "not a natural number")
    else if n.mantissa.toNat % 10 ^ n.exponent = 0 then pure (n.mantissa.toNat / 10 ^ n.exponent)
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

/-- An address: 20 bytes in hex, with or without the `0x` or `0X` marker. -/
def readAddress (field key : String) : Except Error Address := do
  let bytes ← bytesOfDigits field ((hexDigits? key).getD key.toList)
  exactBytes 20 bytes fun size => .invalid field s!"{size} bytes, not 20"

/-- A key or a word of the storage: at most 32 bytes in hex, with or without `0x` or `0X`.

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
  let nonce ← (optional account "nonce").elim (pure 0) fun j => do
    return (← readBounded (field "nonce") 64 j).toUInt64
  let code ← (optional account "code").elim (pure .empty) (readBytes (field "code"))
  -- Each slot is two strings in hex: its key, then its word.
  let storage ← match optional account "storage" with
    | none => pure []
    | some (.obj slots) => slots.toList.mapM fun (slot, value) => do
        return (← readSlot (field s!"storage.{slot}.key") (.str slot),
          U256.fromBeBytes (← readSlot (field s!"storage.{slot}") value))
    | some _ => throw (.notObject (field "storage"))
  -- Two strings such as `0x01` and `0x0001` can write the same key, which must come once.
  let keys : Std.ExtTreeMap Bytes32 U256 := .ofList storage
  if keys.size ≠ storage.length then throw (.invalid (field "storage") "a key is given twice")
  return { address, nonce, balance, code, storage }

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

Only the difficulty and the gas limit are required. -/
def readParams (file : Json) : Except Error GenesisParams := do
  -- A nonzero number, gas used, blob gas used, parent hash or parent beacon block root is refused.
  readZero file "number"
  readZero file "gasUsed"
  readZero file "blobGasUsed"
  -- The genesis block has no parent, so its parent hash is 0.
  if let some j := optional file "parentHash" then
    if (← readFixed "parentHash" 32 j) ≠ 0 then throw (.invalid "parentHash" "not 0 at genesis")
  -- It has no parent beacon block either, so that root is 0 too.
  if let some j := optional file "parentBeaconBlockRoot" then
    if (← readFixed "parentBeaconBlockRoot" 32 j) ≠ 0 then
      throw (.invalid "parentBeaconBlockRoot" "not 0 at genesis")
  -- The mix hash is spelled `mixHash` or `mixhash`, and two spellings must agree.
  if let (some a, some b) := (optional file "mixHash", optional file "mixhash") then
    if (← readFixed "mixHash" 32 a) ≠ (← readFixed "mixhash" 32 b) then
      throw (.invalid "mixHash" "differs from mixhash")
  -- An error names the spelling that the file uses.
  let mixHash := ((optional file "mixHash").map ("mixHash", ·)).orElse fun _ =>
    (optional file "mixhash").map ("mixhash", ·)
  -- A missing base fee is the initial base fee of EIP-1559, and a missing extra data is empty.
  --
  -- Every other missing field is 0.
  return {
    coinbase := ← (optional file "coinbase").elim (pure 0) (readFixed "coinbase" 20)
    difficulty := ← readBounded "difficulty" 256 (← required file "difficulty")
    gasLimit := ← readBounded "gasLimit" 64 (← required file "gasLimit")
    timestamp := ← (optional file "timestamp").elim (pure 0)
      fun j => return BitVec.ofNat 256 (← readBounded "timestamp" 64 j)
    extraData := ← (optional file "extraData").elim (pure .empty) (readBytes "extraData")
    prevRandao := ← mixHash.elim (pure 0) fun (name, j) => readFixed name 32 j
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
