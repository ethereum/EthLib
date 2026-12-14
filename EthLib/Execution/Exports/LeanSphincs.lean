module

public import EthLib.Execution.Exports.Transactions
public import EthLib.Execution.Exports.Rpc
public import EthLib.Execution.Exports.Transition
public import Scheme.Spec

/-!
# `Exports.LeanSphincs`

The check of leanSPHINCS for the protocol verifiers, and the C-ABI exports that pass it.

[EIP-8141][eip-8141] takes leanSPHINCS from the scheme of lean-sphincs that the lakefile pins.

The check runs that scheme's verification, and EthLib writes no second implementation of it.

The exports of blocks, of one transaction and of JSON-RPC pass it to proof frames.

The Engine API exports keep the default checks: they take no payload from Hegotá, which adds proofs.

[eip-8141]: https://github.com/ethereum/EIPs/blob/2a8d5a46622e01fe04eb602965c33fdd1cc6d57f/EIPS/eip-8141.md#protocol-verifiers
-/

@[expose] public section

namespace EthLib.Execution.Evm.Exports

open EthLib.Exports (Result rejectArgument)
open OracleComp OracleSpec

/-- The oracles of the scheme, with Keccak-f[1600] as the permutation.

Its verification asks only for the permutation, so the answers to coins and inverses are never read. -/
def keccakForward : QueryImpl leanSphincs.Model.RandomPermutationOracles Id
  | .inl n => (0 : Fin (n + 1))
  | .inr (.forward x) => leanSphincs.Keccak.keccakF1600 x
  | .inr (.inverse y) => y

/-- Whether a signature of a message verifies under a public key, by the scheme of EIP-8141. -/
def verifyLeanSphincs (publicKey message signature : ByteArray) : Bool :=
  Id.run (simulateQ keccakForward
    (leanSphincs.Spec.verify publicKey.data.toList message.data.toList signature.data.toList))

/-- The checks that the execution exports pass, with the leanSPHINCS check above. -/
def leanSphincsChecks : ProofVerifiers where
  leanSphincs := verifyLeanSphincs

/-! ## Sizes

The Python C extension reads every size through these at module-init time. -/

/-- The bytes of a leanSPHINCS public key. -/
@[export eth_leansphincs_const_public_key_len]
def constPublicKeyLen (_ : Unit) : UInt64 := UInt64.ofNat LEANSPHINCS_PUBLIC_KEY_LENGTH

/-- The bytes of a message that leanSPHINCS signs. -/
@[export eth_leansphincs_const_message_len]
def constMessageLen (_ : Unit) : UInt64 := UInt64.ofNat LEANSPHINCS_MESSAGE_LENGTH

/-- The bytes of a leanSPHINCS signature. -/
@[export eth_leansphincs_const_signature_len]
def constSignatureLen (_ : Unit) : UInt64 := UInt64.ofNat LEANSPHINCS_SIGNATURE_LENGTH

/-! ## Verification -/

/-- leanSPHINCS verification of a signature of a message under a public key, by the scheme alone.

The public key and the message are 36 bytes each, and the signature is 5646 bytes.

It returns 1 for a valid signature and 0 for an invalid one.

Bytes of any other length are rejected with code 0. -/
@[export eth_leansphincs_verify]
def leanSphincsVerifyExport (publicKey message signature : ByteArray) : Result UInt8 := do
  -- No error type covers these lengths of the binding, so their code is 0.
  if publicKey.size = LEANSPHINCS_PUBLIC_KEY_LENGTH then
    if message.size = LEANSPHINCS_MESSAGE_LENGTH then
      if signature.size = LEANSPHINCS_SIGNATURE_LENGTH then
        return if verifyLeanSphincs publicKey message signature then 1 else 0
      else rejectArgument none s!"signature is not {LEANSPHINCS_SIGNATURE_LENGTH} bytes"
    else rejectArgument none s!"message is not {LEANSPHINCS_MESSAGE_LENGTH} bytes"
  else rejectArgument none s!"public key is not {LEANSPHINCS_PUBLIC_KEY_LENGTH} bytes"

end EthLib.Execution.Evm.Exports

namespace EthLib.Execution.Blocks.Exports

open EthLib.Exports (Result PyValue pyExport)

/-- Run the state transition of a block on a chain, and give the state after it.

The arguments are the configuration of the chain, its state and its recent blocks.

Then come the fork and the block, and whether to check the seal of the proof of work.

Proof frames use the leanSPHINCS check of EIP-8141.

It returns the state root, and the RLP list of the accounts of the state, as the chain takes it. -/
@[export eth_state_transition]
def stateTransitionExport (args : PyValue) : Result PyValue :=
  pyExport (stateTransitionOf Evm.Exports.leanSphincsChecks) args

end EthLib.Execution.Blocks.Exports

namespace EthLib.Execution.Transactions.Exports

open EthLib.Exports (Result PyValue pyExport)

/-- Run one transaction on a state, in a block with no transaction before.

The arguments are the name of the fork, the chain ID, the transaction, the state and the block.

The state takes the form of the state root export, and the block is a list of ten items.

Proof frames use the leanSPHINCS check of EIP-8141.

A transaction that may not enter the block fails with the code of its inclusion error.

An error that aborts the run has the code of its state error, or 0.

It returns the state root, the hash of the encoding of the logs, the gas used and the success.

A frame transaction has no success, since each of its frames has a status.

Then come the bytes of the receipt, and the accounts of the state after it.

Each account comes with its code and its storage.

The state after it has no beneficiary reward, since a block pays that. -/
@[export eth_tx_run]
def runExport (args : PyValue) : Result PyValue :=
  pyExport (runOf Evm.Exports.leanSphincsChecks) args

end EthLib.Execution.Transactions.Exports

namespace EthLib.Execution.Rpc.Exports

open EthLib.Exports (Result PyValue pyExport)

/-- Answer requests of the execution JSON-RPC API from the chain that the arguments build.

The arguments are the configuration, the state of the lowest block, and the blocks.

Each block is the name of its fork and its RLP form, the lowest block first.

Then come the head, safe and finalized hashes, the network ID, and whether to check the seal.

Next come the block numbers whose access lists are pruned, while their blocks remain available.

From Glamsterdam, the access-list methods report code 4444 for a pruned list.

The last argument is the list of the texts of the requests.

The configuration may give `mergeForkBlock`, the `FORK_NEXT_VALUE` of EIP-3675.

When the lowest block is not block zero, `eth_config` needs `genesisHash` and `genesisTime` there.

When it is block zero, both are read from it, and any given values must match.

Proof frames use the leanSPHINCS check of EIP-8141, in the blocks and the methods.

It returns the text of the response to each request, in order, or none for a notification.

A block that does not decode or fails its transition has the code of its block error.

Any other bad input has code 0. -/
@[export eth_rpc_serve]
def serveExport (args : PyValue) : Result PyValue :=
  pyExport (serveOf Evm.Exports.leanSphincsChecks) args

end EthLib.Execution.Rpc.Exports
