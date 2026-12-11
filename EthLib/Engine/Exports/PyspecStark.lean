module

public import EthLib.Base.Exports.Bindings
public import EthLib.Engine.Exports.LeanVM

/-!
# `Exports.PyspecStark`

Exports for the tests of the PQ vectors only: four consensus exports with a stand-in for STARKs.

The source of the vectors proves signatures with that stand-in, which is no STARK.

The exports of the bindings accept every STARK proof, and these run the stand-in in its place.

Only an extension built for the tests links them, in a module of their own, with their table.
-/

@[expose] public section

namespace EthLib.Engine.Exports

open Base Consensus Cryptography.Xmss
open EthLib.Exports (Binding Result PyValue pyExport tableData)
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

/-- The methods of the module of the extension that only the tests use, in the order of its table.

The extension holds that module only when it is built for the tests.

Each runs an export of the bindings with the stand-in for STARK proofs of the PQ vectors. -/
def testBindings : List Binding := [
  ⟨"consensus_pyspec_stark_process_operation",
    `EthLib.Engine.Exports.pyspecStarkProcessOperationExport,
    "(name: str, fork: str, handler: str, pre: bytes, operation: bytes, " ++
      "config: dict[str, Any] | None, verify: bool, execution_valid: bool) -> bytes",
    [`EthLib.Consensus.TransitionError], some "TransitionError"⟩,
  ⟨"consensus_pyspec_stark_state_transitions",
    `EthLib.Engine.Exports.pyspecStarkStateTransitionsExport,
    "(name: str, fork: str, pre: bytes, blocks: list[bytes], config: dict[str, Any] | None, " ++
      "verify: bool) -> bytes",
    [`EthLib.Consensus.TransitionError], some "TransitionError"⟩,
  ⟨"consensus_pyspec_stark_fork_choice", `EthLib.Engine.Exports.pyspecStarkForkChoiceExport,
    "(name: str, fork: str, anchor_state: bytes, anchor_block: bytes, " ++
      "steps: list[ForkChoiceStep], verify: bool, config: dict[str, Any] | None) " ++
      "-> list[list[StepRead | ForkChoiceError | None]]",
    [`EthLib.Consensus.ForkChoiceError], some "ForkChoiceError"⟩,
  ⟨"consensus_pyspec_stark_gossip_validation",
    `EthLib.Engine.Exports.pyspecStarkGossipValidationExport,
    "(name: str, fork: str, anchor_state: bytes, anchor_block: bytes, " ++
      "blocks: list[tuple[int, int | None, bytes] | " ++
      "tuple[int, int | None, bytes, bytes | None] | " ++
      "tuple[int, int | None, bytes, bytes | None, bool]], " ++
      "finalized: tuple[int, bytes] | None, topic: str, " ++
      "messages: list[tuple[int, int, bytes] | tuple[int, int, bytes, str]], " ++
      "config: dict[str, Any] | None, verify: bool) -> list[tuple[str, str | None]]",
    [`EthLib.Consensus.ForkChoiceError], some "ForkChoiceError"⟩
]

/-- The table of the module for the tests as plain data, which the binding generator reads. -/
def testBindingsData : List (String × String × String × List String × Option String) :=
  tableData testBindings

end EthLib.Engine.Exports
