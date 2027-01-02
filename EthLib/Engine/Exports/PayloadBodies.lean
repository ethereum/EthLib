module

public import EthLib.Base.Exports.PyValue
public import EthLib.Base.List
public import EthLib.Engine.Capabilities
public import EthLib.Engine.Exports.Errors
public import EthLib.Engine.PayloadBodies

/-!
# `Exports.PayloadBodies`

The C export of `engine_getPayloadBodiesByHash` and `engine_getPayloadBodiesByRange`.

The store crosses as a list of entries, one per block.

The number of the latest known block and the request limit cross beside the store.

An argument that Lean cannot read has code 0.

A second export reads the JSON result of any version, and writes it back.
-/

public section

namespace EthLib.Engine.Exports

open Lean (Json)
open EthLib.Exports (Result PyValue UnreadArgument pyExport rejectArgument toResult)
open EthLib.Base
open EthLib.Execution.Blocks (Withdrawal)

/-- A withdrawal as it crosses: the index, the validator index, the address and the amount. -/
abbrev WithdrawalEntry := UInt64 × UInt64 × Address × UInt64

/-- One block of the store: the hash, the canonical number, the fork, then the body's fields. -/
abbrev BodyEntry := Bytes32 × Option Nat × String × List ByteArray ×
  Option (List WithdrawalEntry) × Option ByteArray

/-- A field of a stored body, which must be given exactly when the block's fork has it. -/
def storeField {α : Type} {f fork : Fork} (what : String) (x : Option α) :
    Result (Since f fork α) :=
  toResult none ((Json.sinceOfOption what x).mapError fun
    | .invalidParams reason => UnreadArgument.mk s!"store: {reason}"
    | e => UnreadArgument.mk s!"store: {reprStr e}")

/-- The hash, the canonical number and the stored body of an entry. -/
def storedOf (entry : BodyEntry) : Result (Bytes32 × Option Nat × StoredBody) := do
  -- An entry holds the block hash, and its number if the block is canonical.
  --
  -- Then come the fork of the block, its transactions, its withdrawals and its block access list.
  let (hash, number, forkName, transactions, withdrawals, accessList) := entry
  -- The methods are specified up to Heze: their version 2 sets no fork bound, and Heze keeps it.
  let fork ← EthLib.Exports.forkUpTo .heze forkName.toUTF8
  -- Each withdrawal is a tuple of the index, the validator index, the address and the amount.
  let withdrawals := withdrawals.map fun ws =>
    ws.map fun (index, validatorIndex, address, amount) =>
      ({ index, validatorIndex, address, amount } : Withdrawal)
  -- The withdrawals are `None` exactly before Shapella.
  let withdrawals ← storeField (f := .shapella) (fork := fork) "withdrawals" withdrawals
  -- The block access list must be `None` before Glamsterdam, and is `None` from it when pruned.
  --
  -- From Glamsterdam, `None` is a pruned list, so the field is always given there.
  let accessList ← storeField (f := .glamsterdam) (fork := fork) "block access list"
    (if .glamsterdam ≤ fork then some accessList else accessList.map some)
  return (hash, number, { fork, transactions, withdrawals, blockAccessList := accessList })

/-- The method of a name, as the version and whether it is by range. -/
def bodiesMethod (method : String) : Option (Nat × Bool) :=
  ((methodVersion "getPayloadBodiesByHash" method).map (·, false)).or
    ((methodVersion "getPayloadBodiesByRange" method).map (·, true))

/-- The answer to a payload bodies request, from a store of bodies.

The arguments are the store's entries, the latest known block, the limit and the request. -/
def payloadBodiesOf (args : List BodyEntry × Nat × Nat × PyValue) : Result PyValue := do
  let (entries, latest, maxRequest, request) := args
  -- A malformed store has code 0.
  let entries ← entries.mapM storedOf
  -- A store holds each block once, and one canonical block at each number.
  unless (Base.firstRepeated (entries.map (·.1))).isNone do
    rejectArgument none "store: two entries with one block hash"
  unless (Base.firstRepeated (entries.filterMap (·.2.1))).isNone do
    rejectArgument none "store: two canonical entries at a number"
  let canonical (n : Nat) : Option StoredBody :=
    (entries.find? (·.2.1 == some n)).map (·.2.2)
  -- A canonical entry must hold the latest known block, and the limit must be at least 32.
  --
  -- Otherwise the export raises with code 0.
  if missing : (canonical latest).isSome = false then
    rejectArgument none s!"store: no canonical entry at the latest known block {latest}"
  else
  if below : maxRequest < MIN_BODIES_REQUEST_LIMIT then
    rejectArgument none s!"store: a limit of {maxRequest}, below {MIN_BODIES_REQUEST_LIMIT}"
  else
  let store : BodyStore := {
    -- The node serves every entry by its hash.
    byHash := fun hash => (entries.find? (·.1 == hash)).map (·.2.2)
    canonical, latest, latest_held := Bool.not_eq_false _ ▸ missing
    maxRequest, le_maxRequest := Nat.not_lt.1 below }
  -- The request is a JSON-RPC request object, with its method and its parameters.
  let request := request.toJson
  -- A request without a method, or with an unknown method, has code 0.
  let some method := (request.getObjValAs? String "method").toOption
    | rejectArgument none "request: no method"
  let some (version, byRange) := bodiesMethod method | rejectArgument none s!"no method {method}"
  let params := request.getObjValD "params"
  -- A JSON-RPC error has the code of its Engine API error, without the sign: 32602 or 38004.
  let answer : Json ← match version, byRange with
    | 1, false =>
      let hashes ← toResult "engine error" (bodiesByHashParams params)
      let bodies ← toResult "engine error" (getPayloadBodiesByHashV1 store hashes)
      pure (payloadBodiesV1Json bodies)
    | 1, true =>
      let range ← toResult "engine error" (bodiesByRangeParams params)
      let bodies ←
        toResult "engine error" (getPayloadBodiesByRangeV1 store range.start range.count)
      pure (payloadBodiesV1Json bodies)
    | _, false =>
      let hashes ← toResult "engine error" (bodiesByHashParams params)
      let bodies ← toResult "engine error" (getPayloadBodiesByHashV2 store hashes)
      pure (payloadBodiesV2Json bodies)
    | _, true =>
      let range ← toResult "engine error" (bodiesByRangeParams params)
      let bodies ←
        toResult "engine error" (getPayloadBodiesByRangeV2 store range.start range.count)
      pure (payloadBodiesV2Json bodies)
  -- The result is the JSON answer, as a Python value.
  return .ofJson answer

/-- The answer to a payload bodies request, from a store of bodies.

The arguments are the store's entries, the latest known block, the limit and the request.

Each entry is the block hash, its canonical number or `None`, and its fork name.

Then come its transactions, its withdrawals or `None`, and its block access list or `None`. -/
@[export eth_engine_get_payload_bodies]
def payloadBodiesExport (args : PyValue) : Result PyValue :=
  pyExport payloadBodiesOf args

/-- A result of a payload bodies method, read at the version of its name and written back. -/
def readPayloadBodiesResultOf (args : String × PyValue) : Result PyValue := do
  let (method, result) := args
  let some (version, _) := bodiesMethod method | rejectArgument none s!"no method {method}"
  let result := result.toJson
  let answer : Json ← if version = 1 then
      payloadBodiesV1Json <$> toResult "engine error" (payloadBodiesV1OfJson result)
    else payloadBodiesV2Json <$> toResult "engine error" (payloadBodiesV2OfJson result)
  return .ofJson answer

/-- The result of an `engine_getPayloadBodiesByHash` or `ByRange` method, read and written back.

The arguments are the method name and the result, as `json.loads` gives it.

A result that does not decode is reported as invalid parameters, with code 32602.

An unknown method name has code 0. -/
@[export eth_engine_read_payload_bodies_result]
def readPayloadBodiesResultExport (args : PyValue) : Result PyValue :=
  pyExport readPayloadBodiesResultOf args

end EthLib.Engine.Exports
