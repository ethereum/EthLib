module

public import EthLib.Base.Exports.PyValue
public import EthLib.Cryptography.Hash.Keccak
public import EthLib.Execution.Rpc.Proof

/-!
# `Exports.GetProof`

Check an answer of `eth_getProof` against a state root, with or without the request.

The answer crosses as the typed value of its JSON: the `result` object of the response.

It is read as the answer of the JSON-RPC method, each field in the pattern of its type.

A malformed address or key, a field missing or out of its pattern, or a bad root has code 0.
-/

public section

namespace EthLib.Engine.Exports

open Lean (Json)
open EthLib.Exports (ExportError Result PyValue UnreadArgument oneLine pyExport toResult)
open EthLib.Base
open EthLib.Execution.Rpc (accountProofOfJson ProofRequestError storageKey verifyAccountProofFor)
open EthLib.Execution.State (AccountOutcome AccountProof)
open EthLib.Cryptography.Hash.Keccak (keccak256)

/-- An answer that does not hold reaches Python with its code, and its message is on one line. -/
instance : ExportError Execution.State.AccountProofError where
  code := Execution.State.AccountProofError.code
  message := oneLine

/-- A request mismatch or a proof error reaches Python with its code, its message on one line. -/
instance : ExportError ProofRequestError where
  code := ProofRequestError.code
  message
    -- A proof error reaches Python as the account proof error alone, without the wrapper.
    | .proof error => oneLine error
    | error => oneLine error

/-- Read the state root and the result object of the response. -/
private def readProof (root : ByteArray) (answer : PyValue) : Result (Hash32 × AccountProof) := do
  let root ← toResult none (Base.exactBytes 32 root fun size =>
    UnreadArgument.mk s!"bad root size: {size}, expected 32")
  let p ← toResult none ((accountProofOfJson answer.toJson).mapError UnreadArgument.mk)
  return (root, p)

/-- An absent account gives `None`, a present one gives one Boolean per slot. -/
private def proofResult : AccountOutcome → Option (List Bool)
  | .absent => none
  | .present slots => some (slots.map fun
      | .set => true
      | .absent => false)

/-- Check the claims of the answer against the state root. -/
def verifyAccountProofOf (args : ByteArray × PyValue) : Result (Option (List Bool)) := do
  let (root, p) ← readProof args.1 args.2
  return proofResult (← toResult "answer does not hold" (p.verify keccak256 root))

/-- Check an answer of `eth_getProof` against a 32-byte state root, with Keccak-256.

The arguments are the state root and the `result` object of the response.

`None` means that the proof shows no account at the address.

The answer then has nonce and balance 0, zero hashes, and each slot the word 0 with no proof node.

Otherwise each slot is true when it is set and holds its value, and false when it is not set.

A field that is missing or out of its pattern, or a root that is not 32 bytes, has code 0.

An answer that does not hold has the code of its fault. -/
@[export eth_trie_verify_account_proof]
def verifyAccountProofExport (args : PyValue) : Result PyValue :=
  pyExport verifyAccountProofOf args

/-- Read the address and keys as in the RPC request and check the answer against them. -/
def verifyAccountProofForOf (args : ByteArray × String × List String × PyValue) :
    Result (Option (List Bool)) := do
  let (root, address, keys, answer) := args
  let a ← toResult none
    ((Serialization.JsonRpc.address "address" (.str address)).mapError UnreadArgument.mk)
  -- The request determines which slots the answer must give as quantities and which as bytes.
  let keys ← toResult none
    ((keys.mapM fun key => storageKey "storage key" (.str key)).mapError UnreadArgument.mk)
  let (root, p) ← readProof root answer
  let outcome ← toResult "answer does not hold" (verifyAccountProofFor keccak256 root a keys p)
  return proofResult outcome

/-- Check an `eth_getProof` result against a trusted state root and the request.

Return `None` for an absent account, else whether each requested slot is set, in order.

A malformed root, address, key or answer has code 0.

Another address has code 601, and other keys code 602.

A proof that does not hold has the code of its fault. -/
@[export eth_trie_verify_account_proof_for]
def verifyAccountProofForExport (args : PyValue) : Result PyValue :=
  pyExport verifyAccountProofForOf args

end EthLib.Engine.Exports
