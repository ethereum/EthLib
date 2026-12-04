module

public import EthLib.Engine.Json
public import EthLib.Execution.Network.Transactions

/-!
# `Engine.GetInclusionList`

The method `engine_getInclusionListV1`, from Bogota.

A member of the inclusion list committee asks its execution layer for transactions.

A step comment names a step of the specification of the method.

Sources, at commit `1ca0818` of execution-apis and `edba685` of EIPs:

- [`bogota.md`][bogota]: the method and the bound
- [EIP-7805][il-building], in IL Building: the same bound of 8 KiB, over the EIP-2718 encodings
- [EIP-7805][engine-api], in Engine API Changes: no transaction that step 2 of its check skips
- [EIP-7805][el-check], in Execution Layer: step 2, which skips blob and frame transactions

[bogota]: https://github.com/ethereum/execution-apis/blob/1ca0818569467cff85b7f41372f22e728d5daa14/src/engine/bogota.md#engine_getinclusionlistv1
[il-building]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7805.md#il-building
[engine-api]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7805.md#engine-api-changes
[el-check]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7805.md#execution-layer
-/

@[expose] public section

namespace EthLib.Engine

open Lean (Json)
open EthLib.Engine.Json
open EthLib.Serialization.JsonRpc

/-- The most bytes that the transactions of an inclusion list hold together: `2^13`. -/
def MAX_TRANSACTIONS_BYTES_PER_INCLUSION_LIST : Nat :=
  -- The constant of `bogota.md`, `2^13 = 8192`, the bound that EIP-7805 states as 8 KiB.
  2 ^ 13

/-- Whether an encoded transaction has a type that step 2 of the check of EIP-7805 skips.

Those are the blob transactions of EIP-4844 and the frame transactions of EIP-8141.

EthLib reads only the type, which is exact while no other type carries blobs. -/
def skippedByInclusionList (tx : ByteArray) : Bool :=
  -- EIP-2718: a first byte of at most `0x7f` is the type, and a legacy transaction starts higher.
  --
  -- EIP-7805, Execution Layer, step 2: skip `T` if it carries blobs or is a frame transaction.
  --
  -- At Hegotá, only the types `0x03` and `0x06` carry versioned hashes of blobs.
  --
  -- A transaction of type `0x03` carries at least one blob.
  tx[0]? == some Execution.Network.BLOB_TX_TYPE || tx[0]? == some Execution.Network.FRAME_TX_TYPE

/-- The transactions of an inclusion list, from candidates in the order that the node prefers.

A candidate whose type step 2 of the check skips is left out.

The bytes already taken start at `taken`. -/
def selectInclusionList (taken : Nat) : List ByteArray → List ByteArray
  | [] => []
  | tx :: rest =>
    -- Step 1.1: every transaction has non-zero length, at least 1 byte.
    --
    -- Step 1.3: the total byte length of the list does not exceed 8192 bytes.
    --
    -- EIP-7805, Engine API Changes: the method should omit what step 2 of its check skips.
    if tx.size ≠ 0 ∧ taken + tx.size ≤ MAX_TRANSACTIONS_BYTES_PER_INCLUSION_LIST ∧
        !skippedByInclusionList tx then
      tx :: selectInclusionList (taken + tx.size) rest
    -- EthLib drops an empty candidate, a skipped one, and one that would pass the bound.
    --
    -- It then tries the next candidate, so a shorter one later in the order may still join.
    else selectInclusionList taken rest

/-- The parameters of the method: none, so an empty array. -/
def getInclusionListParams (params : Json) : Decode Unit := do
  match ← paramsArray params with
  -- Request: the parameters are the empty array.
  | [] => pure ()
  -- The source names no error for a parameter, and EthLib gives `-32602`, invalid params.
  | params => invalid s!"params: got {params.length}, expected 0"

/-- The answer of the method, from candidates in the order that the node prefers. -/
def getInclusionList (candidates : List ByteArray) (params : Json) :
    Decode (List ByteArray) := do
  getInclusionListParams params
  -- Step 1: a list of transactions from the local view of the mempool of the node.
  --
  -- Step 2 leaves the strategy of selection to the node, so the candidates are an input here.
  --
  -- Response: an `Array of DATA`, each a transaction of EIP-2718.
  --
  -- EthLib takes each candidate to be one, and reads only its type.
  --
  -- Step 1.2: the list should include no blob transaction, and the selection drops them.
  return selectInclusionList 0 candidates

end EthLib.Engine
