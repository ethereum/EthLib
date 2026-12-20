module

public import EthLib.Execution.Rpc.Transaction

/-!
# `Execution.Rpc.GenericTransaction`

The transaction of a call request.

Source: [`transaction.yaml`][tx], at commit `074c220` of execution-apis: the fields and their types.

[tx]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/transaction.yaml
-/

@[expose] public section

namespace EthLib.Execution.Rpc

open Lean (Json)
open EthLib.Base
open EthLib.Serialization.JsonRpc
open EthLib.Execution.Transactions (Access Authorization TxType)

/-- The transaction of a call request, each field none when the request leaves it out.

The methods of `execute.yaml` take it, as do the methods that sign, fill or send a transaction. -/
structure GenericTransaction where
  /-- The type of the transaction, the byte as the request names it. -/
  type : Option UInt8 := none
  /-- The nonce of the sender, which a call does not read. -/
  nonce : Option Nat := none
  /-- The recipient: none, from an absent or `null` field, for a creation. -/
  to : Option Address := none
  /-- The sender, the field `from`, which a request need not sign. -/
  sender : Option Address := none
  /-- The gas limit. -/
  gas : Option Nat := none
  /-- The wei that the transaction sends. -/
  value : Option Nat := none
  /-- The call data, or the init code of a creation. -/
  input : Option ByteArray := none
  /-- The price per gas of a legacy or type 1 transaction. -/
  gasPrice : Option Nat := none
  /-- The most wei per gas that the sender pays above the base fee. -/
  maxPriorityFeePerGas : Option Nat := none
  /-- The most wei per gas that the sender pays in all. -/
  maxFeePerGas : Option Nat := none
  /-- The most wei per blob gas that the sender pays. -/
  maxFeePerBlobGas : Option Nat := none
  /-- The access list of EIP-2930. -/
  accessList : Option (List Access) := none
  /-- The versioned hashes of the blobs of EIP-4844. -/
  blobVersionedHashes : Option (List Cryptography.Kzg.VersionedHash) := none
  /-- The blobs, which a call does not read. -/
  blobs : Option (List ByteArray) := none
  /-- The commitments of the blobs, which a call does not read. -/
  commitments : Option (List ByteArray) := none
  /-- The proofs of the blobs, which a call does not read. -/
  proofs : Option (List ByteArray) := none
  /-- The chain that the transaction is valid on. -/
  chainId : Option Nat := none
  /-- The authorization list of EIP-7702. -/
  authorizationList : Option (List Authorization) := none

/-- The names of the fields of the schema, the properties of [`GenericTransaction`][schema].

[schema]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/transaction.yaml#L519-L600 -/
def genericTransactionFields : List String :=
  ["type", "nonce", "to", "from", "gas", "value", "input", "gasPrice", "maxPriorityFeePerGas",
    "maxFeePerGas", "maxFeePerBlobGas", "accessList", "blobVersionedHashes", "blobs",
    "commitments", "proofs", "chainId", "authorizationList"]

/-- The transaction of a call request, from an object with only the fields of the schema.

A field outside the schema is rejected even when its value is `null`. -/
def genericTransaction (j : Json) : Read GenericTransaction := do
  -- The schema allows no field that it does not name.
  if let .obj kvs := j then
    unless hasOnly kvs.toList genericTransactionFields do
      reject "transaction: a field outside the schema"
  -- Every field is optional, and only `to` may be `null` in the schema.
  --
  -- Here any field of the schema whose value is `null` counts as absent, as for the other readers.
  --
  -- That is a leniency beyond the schema.
  let fs ← fields "transaction" j
  let opt {α : Type} (name : String) (f : String → Json → Read α) : Read (Option α) :=
    (fs.lookup name).mapM (f name)
  -- The type is a byte, and every other number a `uint` with no bound.
  --
  -- A call that runs the request checks the bounds.
  --
  -- The numbers of an authorization are read with the bounds of a signed authorization.
  return {
    type := ← opt "type" byte
    nonce := ← opt "nonce" uint
    to := ← opt "to" address
    sender := ← opt "from" address
    gas := ← opt "gas" uint
    value := ← opt "value" uint
    input := ← opt "input" bytes
    gasPrice := ← opt "gasPrice" uint
    maxPriorityFeePerGas := ← opt "maxPriorityFeePerGas" uint
    maxFeePerGas := ← opt "maxFeePerGas" uint
    maxFeePerBlobGas := ← opt "maxFeePerBlobGas" uint
    accessList := ← opt "accessList" fun what => array what access
    blobVersionedHashes := ← opt "blobVersionedHashes" fun what =>
      array what (versionedHash "blob hash")
    blobs := ← opt "blobs" fun what => array what (bytes "blob")
    commitments := ← opt "commitments" fun what => array what (bytes "commitment")
    proofs := ← opt "proofs" fun what => array what (bytes "proof")
    chainId := ← opt "chainId" uint
    authorizationList := ← opt "authorizationList" fun what => array what authorization }

namespace GenericTransaction

/-- Whether the request names a fee per gas: a gas price, a fee cap or a priority fee.

A blob fee cap alone names no fee. -/
def namesFee (tx : GenericTransaction) : Bool :=
  -- A gas price, a fee cap or a priority fee, and not the blob fee cap.
  tx.gasPrice.isSome || tx.maxFeePerGas.isSome || tx.maxPriorityFeePerGas.isSome

/-- The kind that the fields of a request imply, EthLib's choice: the latest with its fields. -/
def inferredKind (tx : GenericTransaction) : TxType :=
  -- An authorization list: EIP-7702.
  if tx.authorizationList.isSome then .setCode
  -- Blob hashes or a blob fee cap: EIP-4844.
  else if tx.blobVersionedHashes.isSome || tx.maxFeePerBlobGas.isSome then .blob
  -- A fee cap or a priority fee: EIP-1559.
  else if tx.maxFeePerGas.isSome || tx.maxPriorityFeePerGas.isSome then .feeMarket
  -- An access list: EIP-2930.
  else if tx.accessList.isSome then .accessList
  -- Else a legacy transaction.
  else .legacy

/-- The kind of the request: its type, else the kind its fields imply; none for no type. -/
def kind (tx : GenericTransaction) : Option TxType :=
  match tx.type with
  -- The type of the request, when it names one, and none for a byte of no type.
  | some byte => TxType.ofByte? byte
  -- Else the kind its fields imply, where a simulation takes its own default instead.
  | none => some tx.inferredKind

end GenericTransaction

end EthLib.Execution.Rpc
