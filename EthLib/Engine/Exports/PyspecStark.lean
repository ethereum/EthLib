module

public import EthLib.Engine.Exports.LeanVM

/-!
# `Exports.PyspecStark`

Exports for the tests of the PQ vectors only: four consensus exports with a stand-in for STARKs.

The source of the vectors proves signatures with that stand-in, which is no STARK.

The exports of the bindings accept every STARK proof, and these run the stand-in in its place.
-/

@[expose] public section

namespace EthLib.Engine.Exports

open Base Consensus Cryptography.Xmss
open EthLib.Exports (Result PyValue pyExport)
open EthLib.Consensus.Exports

/-- The stand-in for a STARK proof of the vectors: each signature of each statement, end to end.

The signatures follow the statements in order, and the keys of each statement in order.

It accepts a proof when the check accepts each signature, and no byte is left after the last.

It hides nothing, and proves only what the signatures prove. -/
def pyspecStarkStandIn (verify : XMSSPubkey → Bytes32 → XMSSSignature → Bool)
    (statements : Array XMSSAggregateStatement) (proof : ByteArray) : Bool := Id.run do
  let mut offset := 0
  for statement in statements do
    for key in statement.pubkeys do
      -- Each signature takes the same number of bytes.
      let bytes := proof.extract offset (offset + XMSS_SIGNATURE_SIZE.toNat)
      if size : bytes.data.size = XMSS_SIGNATURE_SIZE.toNat then
        unless verify key statement.message ⟨bytes.data, size⟩ do return false
      else return false
      offset := offset + XMSS_SIGNATURE_SIZE.toNat
  return offset == proof.size

/-- The checks of the bindings, with the stand-in of the vectors for STARK proofs. -/
def pyspecStarkChecks : SignatureChecks :=
  let xmss := SignatureChecks.leanVM.xmss
  { SignatureChecks.leanVM with
    xmss := { xmss with verifyAggregates := pyspecStarkStandIn xmss.verify } }

/-- For the tests of the vectors: the state after a block operation, with the STARK stand-in.

The arguments are those of the export of a block operation. -/
@[export eth_consensus_pyspec_stark_process_operation]
def pyspecStarkProcessOperationExport (args : PyValue) : Result PyValue :=
  pyExport (processOperationOf pyspecStarkChecks) args

/-- For the tests of the vectors: the state after signed blocks, with the STARK stand-in.

The arguments are those of the export of signed blocks in order. -/
@[export eth_consensus_pyspec_stark_state_transitions]
def pyspecStarkStateTransitionsExport (args : PyValue) : Result PyValue :=
  pyExport (stateTransitionsOf pyspecStarkChecks) args

/-- For the tests of the vectors: the outcomes of a fork choice case, with the STARK stand-in.

The arguments are those of the export of the fork choice. -/
@[export eth_consensus_pyspec_stark_fork_choice]
def pyspecStarkForkChoiceExport (args : PyValue) : Result PyValue :=
  pyExport (forkChoice pyspecStarkChecks) args

/-- For the tests of the vectors: the outcomes of gossip messages, with the STARK stand-in.

The arguments are those of the export of gossip validation. -/
@[export eth_consensus_pyspec_stark_gossip_validation]
def pyspecStarkGossipValidationExport (args : PyValue) : Result PyValue :=
  pyExport (gossipValidationOf pyspecStarkChecks envelopeBlockHash) args

end EthLib.Engine.Exports
