module

public import EthLib.Serialization.JsonRpc
public import EthLib.Execution.Blocks.Withdrawal
public import EthLib.Cryptography.Kzg.Types

/-!
# `Execution.Rpc.Json`

The JSON form of a withdrawal and of a versioned hash, as the JSON-RPC APIs exchange them.

Sources, at commit `074c220` of execution-apis:

- [WithdrawalV1][wv1] of the Engine API: the four fields, with a 64-bit amount
- the JSON-RPC schema [`Withdrawal`][wrpc]: the same fields, with a 64-bit amount in Gwei
- the pattern of [`hash32`][types], which a versioned hash has in the [transaction][tx] schema
- the same pattern in the [Engine schema][payload] of the parameters of `engine_newPayload`
- the [encoding][encoding] of the Engine API, which allows uppercase digits, unlike that schema

[wv1]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/shanghai.md#withdrawalv1
[wrpc]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/withdrawal.yaml
[types]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/base-types.yaml
[tx]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/transaction.yaml
[payload]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/openrpc/methods/payload.yaml
[encoding]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/common.md#encoding
-/

@[expose] public section

namespace EthLib.Execution.Rpc

open Lean (Json)
open EthLib.Serialization.JsonRpc
open EthLib.Execution.Blocks (Withdrawal)
open EthLib.Cryptography.Kzg (VersionedHash)

/-- A withdrawal, with exactly its four fields.

Both sources bound the amount at 64 bits.

Its numbers take uppercase digits only when `upper` allows them, as the Engine encoding does. -/
def withdrawal (j : Json) (upper : Bool := false) : Read Withdrawal := do
  let fs ← fields "withdrawal" j
  -- An object with exactly four fields: the index, the validator index, the address, the amount.
  unless hasExactly fs ["index", "validatorIndex", "address", "amount"] do
    reject "withdrawal: wrong fields"
  return {
    index := ← uint64 "index" (← field "withdrawal" fs "index") upper
    validatorIndex := ← uint64 "validatorIndex" (← field "withdrawal" fs "validatorIndex") upper
    address := ← address "address" (← field "withdrawal" fs "address")
    amount := ← uint64 "amount" (← field "withdrawal" fs "amount") upper }

/-- A withdrawal as the JSON-RPC APIs write it.

Every 64-bit number is below `2^256`, and both APIs write numbers alike, so one writer serves both.
-/
def withdrawalJson (w : Withdrawal) : Json :=
  Json.mkObj [("index", quantityJson w.index.toNat),
    ("validatorIndex", quantityJson w.validatorIndex.toNat),
    ("address", dataJson w.address.toList), ("amount", quantityJson w.amount.toNat)]

/-- A versioned hash of EIP-4844: exactly 32 bytes, in lowercase hex unless `upper` allows `A-F`.

The version byte is not checked here. -/
def versionedHash (what : String) (j : Json) (upper : Bool := false) : Read VersionedHash :=
  -- `hash32`: `0x`, then 64 lowercase hex digits, as `^0x[0-9a-f]{64}$` asks.
  --
  -- The Engine encoding allows `A-F` as well.
  VersionedHash.mk <$> fixedBytes what 32 j upper

/-- A versioned hash as JSON: `0x`, then its 32 bytes in lowercase hex. -/
def versionedHashJson (h : VersionedHash) : Json := dataJson h.bytes.toList

end EthLib.Execution.Rpc
