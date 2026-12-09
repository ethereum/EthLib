module

public import Statement.LeanSphincs
public import EthLib.Execution.Exports.Transactions
public import EthLib.Execution.Exports.Transition

/-!
# `Exports.LeanSphincs`

leanVM's leanSPHINCS check for the protocol verifiers, and the C-ABI exports that pass it.

leanVM defines leanSPHINCS and its verification, and EIP-8141 takes the scheme from leanVM.

So leanVM is the source of the check, in [`formal/Statement/LeanSphincs.lean`][sphincs].

There `Sphincs.verifyWithKeccak` is the verification over Keccak-256.

This is the one C export that imports leanVM, and through it Mathlib and VCVio.

Its own Lake library leaves it out of the shared library of the other exports.

The exports here run blocks and transactions with leanVM's check, where the specification takes it.

[sphincs]: https://github.com/leanEthereum/leanVM/blob/7784c66c30b7dd8e06423058190a7cb4f73511ef/formal/Statement/LeanSphincs.lean#L654-L656
-/

@[expose] public section

namespace EthLib.Execution.Evm

/-- The checks with leanVM's leanSPHINCS verification of the same bytes.

They reject a string of any other length than a signature. -/
def ProofVerifiers.leanVM : ProofVerifiers where
  leanSphincs key message signature :=
    if h : signature.data.size = _root_.Sphincs.signatureByteCount then
      _root_.Sphincs.verifyWithKeccak ⟨key⟩ ⟨message⟩ ⟨⟨signature.data, h⟩⟩
    else false

end EthLib.Execution.Evm

namespace EthLib.Execution.Evm.Exports

open EthLib.Exports (Result rejectArgument)

/-- leanSPHINCS verification of a signature of a message under a public key, by leanVM.

The key and the message are 32 bytes each, and the signature 7740 bytes.

Bytes of any other length are rejected with code 0. -/
@[export eth_leansphincs_verify]
def leanSphincsVerifyExport (publicKey message signature : ByteArray) : Result UInt8 := do
  -- No error type covers these lengths of the binding, so their code is 0.
  if hk : publicKey.size = 32 then
    if hm : message.size = 32 then
      if signature.size = LEANSPHINCS_SIGNATURE_LENGTH then
        let key : Base.Bytes32 := ⟨publicKey.data, hk⟩
        let msg : Base.Bytes32 := ⟨message.data, hm⟩
        -- The check of the leanSPHINCS protocol verifier, with leanVM's checks.
        return if leanSphincsVerifier .leanVM key msg signature then 1 else 0
      else rejectArgument none s!"signature is not {LEANSPHINCS_SIGNATURE_LENGTH} bytes"
    else rejectArgument none "message is not 32 bytes"
  else rejectArgument none "public key is not 32 bytes"

end EthLib.Execution.Evm.Exports

namespace EthLib.Execution.Blocks.Exports

open EthLib.Exports (Result PyValue pyExport)

/-- Run the state transition of a block on a chain, and give the state after it.

The arguments are the configuration of the chain, its state and its recent blocks.

Then come the fork and the block, and whether to check the seal of the proof of work.

Proof frames run leanVM's leanSPHINCS check.

It returns the state root, and the RLP list of the accounts of the state, as the chain takes it. -/
@[export eth_state_transition]
def stateTransitionExport (args : PyValue) : Result PyValue :=
  pyExport (stateTransitionOf .leanVM) args

end EthLib.Execution.Blocks.Exports

namespace EthLib.Execution.Transactions.Exports

open EthLib.Exports (Result PyValue pyExport)

/-- Run one transaction on a state, in a block with no transaction before.

The arguments are the name of the fork, the chain ID, the transaction, the state and the block.

The state takes the form of the state root export, and the block is a list of ten items.

Proof frames run leanVM's leanSPHINCS check.

A transaction that may not enter the block fails with the code of its inclusion error.

An error that aborts the run has the code of its state error, or 0.

It returns the state root, the hash of the encoding of the logs, the gas used and the success.

A frame transaction has no success, since each of its frames has a status.

Then come the bytes of the receipt, and the accounts of the state after it.

Each account comes with its code and its storage.

The state after it has no beneficiary reward, since a block pays that. -/
@[export eth_tx_run]
def runExport (args : PyValue) : Result PyValue :=
  pyExport (runOf .leanVM) args

/-- The trace of one transaction in the lines of EIP-3155: one per step, then the summary.

The arguments are those of the run export.

They are the name of the fork, the chain ID, the transaction, the state and the block. -/
@[export eth_tx_trace_eip3155]
def traceEip3155Export (args : PyValue) : Result PyValue :=
  pyExport (traceEip3155Of .leanVM) args

end EthLib.Execution.Transactions.Exports
