module

public import EthLib.Execution.Rpc.Account
public import EthLib.Execution.State.AccountProof

/-!
# `Execution.Rpc.Proof`

The answer of `eth_getProof`, and its JSON form.

Sources, at commit `074c220` of execution-apis:

- the [method text][method] of [`state.yaml`][state]: the slot order and the form of each key
- the [`AccountProof` schema][schema]: the fields of the answer

[state]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/eth/state.yaml
[method]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/eth/state.yaml#L165-L204
[schema]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/state.yaml#L1-L63
-/

@[expose] public section

namespace EthLib.Execution.Rpc

open Lean (Json)
open EthLib.Base
open EthLib.Serialization.JsonRpc
open EthLib.Execution.State (AccountProof StorageKey StorageProof)

/-- A storage key of a request: at most 64 hex digits, read as a slot.

A key of 63 or 64 digits comes back in the answer as 32 bytes, and any other key as a number. -/
def storageKey (what : String) (j : Json) : Read StorageKey := do
  -- The type of the schema: at most 64 hex digits, read as a number on 32 bytes, so 0x is 0.
  let slot ← bytesMax32 what j
  -- The method: a key of 63 or 64 digits comes back as 32 bytes, and any other as a number.
  let digits ← hexDigits what j
  return { slot, asBytes := 63 ≤ digits.size }

/-- The key of a slot of an answer: 32 bytes, or a quantity, as the schema of the answer allows.

A key of 64 hex digits is 32 bytes, and any other key must be a quantity without leading zeros. -/
def answerKey (what : String) (j : Json) : Read StorageKey := do
  let slot ← bytesMax32 what j
  let digits ← hexDigits what j
  -- The schema: 32 bytes for 64 digits, else a quantity without leading zeros.
  if digits.size = 64 then return { slot, asBytes := true }
  let _ ← quantity what 256 j
  return { slot, asBytes := false }

/-- The JSON of a storage key, in the form in which the request gave it. -/
def storageKeyJson (key : StorageKey) : Json :=
  if key.asBytes then dataJson key.slot.toList else quantityJson (ByteOrder.ofBE key.slot.toList)

/-- The nodes of a proof, each a byte string. -/
def proofNodes (what : String) (j : Json) : Read (List ByteArray) :=
  array what (bytes what) j

/-- The properties of the [`StorageProof`][schema] schema, which allows no other.

[schema]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/state.yaml#L41-L63 -/
def storageProofKeys : List String := ["key", "value", "proof"]

/-- The properties of the [`AccountProof`][schema] schema, which allows no other.

[schema]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/state.yaml#L1-L40 -/
def accountProofKeys : List String :=
  ["address", "accountProof", "balance", "codeHash", "nonce", "storageHash", "storageProof"]

/-- One slot of an answer: its key, its word and the nodes of its proof. -/
def storageProofOfJson (j : Json) : Read StorageProof := do
  -- The `StorageProof` schema: `key`, `value` and `proof`, and no other property.
  onlyKeys "slot" storageProofKeys j
  let fs ← fields "slot" j
  return { key := ← answerKey "key" (← field "slot" fs "key")
           value := BitVec.ofNat 256 (← quantity "value" 256 (← field "slot" fs "value"))
           proof := ← proofNodes "proof" (← field "slot" fs "proof") }

/-- An answer of `eth_getProof`, from the value of its JSON.

Its fields are those of the `AccountProof` schema. -/
def accountProofOfJson (j : Json) : Read AccountProof := do
  -- The `AccountProof` schema: its seven properties, and no other property.
  onlyKeys "answer" accountProofKeys j
  let fs ← fields "answer" j
  let field := field "answer" fs
  -- The schema: an address of 20 bytes, a nonce below `2^64`, and a balance below `2^256`.
  --
  -- A code hash and a storage root of 32 bytes, and each node of a proof a byte string.
  --
  -- The writer does not bound the nonce, so the reader takes back only a nonce below `2^64`.
  return {
    address := ← address "address" (← field "address")
    nonce := ← quantity "nonce" 64 (← field "nonce")
    balance := BitVec.ofNat 256 (← quantity "balance" 256 (← field "balance"))
    codeHash := ← fixedBytes "codeHash" 32 (← field "codeHash")
    storageHash := ← fixedBytes "storageHash" 32 (← field "storageHash")
    accountProof := ← proofNodes "accountProof" (← field "accountProof")
    storageProof := ← array "storageProof" storageProofOfJson (← field "storageProof") }

/-- The JSON of the nodes of a proof. -/
def proofNodesJson (nodes : List ByteArray) : Json :=
  listJson (dataJson ·.toList) nodes

/-- The JSON of one slot: the key in the form of the request, the word and the proof. -/
def storageProofJson (s : StorageProof) : Json :=
  Json.mkObj [("key", storageKeyJson s.key),
    ("value", quantityJson s.value.toNat), ("proof", proofNodesJson s.proof)]

/-- The JSON of an answer of `eth_getProof`. -/
def accountProofJson (p : AccountProof) : Json :=
  -- The address in lower case, as the fixtures write it.
  Json.mkObj [("address", dataJson p.address.toList),
    ("accountProof", proofNodesJson p.accountProof),
    ("balance", quantityJson p.balance.toNat),
    ("codeHash", dataJson p.codeHash.toList),
    ("nonce", quantityJson p.nonce),
    ("storageHash", dataJson p.storageHash.toList),
    ("storageProof", listJson storageProofJson p.storageProof)]

/-- Why an answer of `eth_getProof` fails the check against a request and a state root. -/
inductive ProofRequestError where
  /-- The answer names another address. -/
  | addressMismatch
  /-- The keys differ in number, order, slot or form. -/
  | keysMismatch
  /-- The answer matches the request but fails the proof check. -/
  | proof (error : State.AccountProofError)
  deriving DecidableEq, Repr

/-- A mismatch takes a code from 601, above every code of an account proof error. -/
def ProofRequestError.code : ProofRequestError → UInt32
  | .addressMismatch => 601
  | .keysMismatch => 602
  | .proof error => error.code

/-- Check an `eth_getProof` answer against the request and the state root of the chosen block.

The caller supplies the trusted root. -/
def verifyAccountProofFor (hash : ByteArray → Hash32) (stateRoot : Hash32) (a : Address)
    (keys : List StorageKey) (answer : AccountProof) :
    Except ProofRequestError State.AccountOutcome :=
  -- The method asks for a proof of the requested address.
  if answer.address = a then
    -- One entry per key in request order, including duplicates and the return form of each key.
    if answer.storageProof.map (·.key) = keys then
      -- A request that matches still needs the account and every slot to hold against the root.
      (answer.verify hash stateRoot).mapError .proof
    else .error .keysMismatch
  else .error .addressMismatch

namespace ChainView

/-- The most storage keys of one request of `eth_getProof`, an EthLib choice.

The [method][method] asks a node to take at least 1024 keys, and lets it set a limit above that.

[method]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/eth/state.yaml#L177-L178 -/
def maxProofKeys : Nat := 1024

/-- The proof of an address and some of its slots after a block, as `eth_getProof` gives it.

A request with more than 1024 storage keys is an invalid parameter.

The source does not bound how far back a node serves proofs.

Here the node serves them at every block that it holds, so it never gives the error 4444.

That error is for a node that drops old state. -/
def accountProof (v : ChainView) (a : Address) (keys : List StorageKey) (p : BlockParam) :
    Except RpcError AccountProof :=
  -- The method: one slot for each key, in the order of the request, even for a key given twice.
  --
  -- The method: a request over the limit of the node gets code -32602.
  --
  -- The keys are counted before any trie is read.
  if maxProofKeys < keys.length then
    .error (RpcError.invalidParams s!"storage keys: more than {maxProofKeys}")
  else
  -- EthLib's choice: a trie of the state that the node cannot encode gets code -32603.
  v.ofBlock p fun r =>
    (AccountProof.ofState Cryptography.Hash.Keccak.keccak256 r.postState a keys).mapError fun _ =>
      internalError.toRpcError (some "proof: the state has no proof")

end ChainView

end EthLib.Execution.Rpc
