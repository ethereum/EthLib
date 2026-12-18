module

public import EthLib.Cryptography.Xmss.Checks
public import EthLib.Execution.Exports.LeanSphincs
public import EthLib.Consensus.Exports.BeaconApiBlocks
public import EthLib.Consensus.Exports.BeaconApiChainEvents
public import EthLib.Consensus.Exports.BeaconApiDebug
public import EthLib.Consensus.Exports.BeaconApiPost
public import EthLib.Consensus.Exports.BeaconApiSyncing
public import EthLib.Consensus.Exports.BeaconApiValidatorData
public import EthLib.Consensus.Exports.BuilderApi
public import EthLib.Consensus.Exports.ForkChoice
public import EthLib.Consensus.Exports.Handshake
public import EthLib.Consensus.Exports.HonestProposer
public import EthLib.Consensus.Exports.OptimisticSync
public import EthLib.Consensus.Exports.Transition
public import EthLib.Engine.ExecutionEngine
public import EthLib.Engine.Exports.BeaconApiEvents
public import EthLib.Engine.Exports.PreparePayload
public import EthLib.Engine.Exports.Testing

/-!
# `Exports.LeanVM`

This root imports the leanSPHINCS export and holds the consensus exports that check signatures.

Those include the answers of the Beacon API that read the store of a fork choice case.

They also include the check of a fetched bid and the submission of a full block to a builder.

They also include the forkchoice update of a proposer and the finalized block hash of a store.

They also include the event of the payload attributes of a proposer at Gloas, on a store.

Those exports check BLS signatures before PQ and leanXMSS signatures from PQ.

For STARK proofs the caller supplies a verifier: the bindings pass [leanVM's][aggregate].

Neither the signature nor the proof check enforces the leaf rule of [draft EIP-8530][leaves].

Every export here accepts PQ, except that event, which the Beacon API gives only before Heze.

At PQ the upgrade checks no signature, and the other exports run the leanXMSS check.

Each export takes the verifier first, so that all of them have the same C interface.

Gossip validation and the publish endpoints need the block hash of an execution header.

So the module sits among the Engine exports, which may import both layers.

[leaves]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#keys-and-signatures

[aggregate]: https://github.com/leanEthereum/leanVM/blob/9e2be15fa108cebd2b374f20e7e5955af6cacdbf/doc/leanvm/body/10-ethereum.tex#L6-L10
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib.Exports (PyValue toPy)
open Cryptography.Xmss

/-- The proof and the claims for leanVM protocol 12.

Each claim pairs a leanXMSS key with the full message, without the signing leaf index.

leanVM's verifier ignores the order and the repeats of the pairs. -/
def aggregateProofArgs (statements : Array XMSSAggregateStatement) (proof : ByteArray) :
    PyValue :=
  -- Recursive aggregation: the proof travels separately from its claims.
  let claims := statements.toList.flatMap fun statement =>
    statement.pubkeys.toList.map fun key => (key.bytes, statement.message)
  toPy (proof, claims)

/-- The checks of the bindings, with the caller's verdict on aggregate proofs. -/
def SignatureChecks.leanVM (verifyProof : PyValue → Bool) : SignatureChecks :=
  { SignatureChecks.bls with
    xmss := XMSSChecks.leanVM fun statements proof =>
      verifyProof (aggregateProofArgs statements proof) }

end EthLib.Consensus

namespace EthLib.Consensus.Exports

open EthLib.Exports (Result PyValue pyExport)

/-- The state after a block operation of a handler of the vectors, as SSZ bytes.

The preset, the configuration and the fork are named by `str`, and the handler too.

The signature checks run unless the verify flag is false.

From PQ EthLib checks leanXMSS signatures and the supplied verifier checks the proofs.

The last argument is the answer of the execution layer to a payload. -/
@[export eth_consensus_process_operation]
def processOperationExport (verifyProof : PyValue → Bool) (args : PyValue) :
    Result PyValue :=
  pyExport (processOperationOf (.leanVM verifyProof)) args

/-- The state after a signed block, as SSZ bytes, with the signature and the state root checked.

The preset, the configuration and the fork are named by `str`.

The signature checks run unless the last argument is false.

From PQ EthLib checks leanXMSS signatures and the supplied verifier checks the proofs.

The execution layer accepts every payload, as in the vectors, which fix no answer for blocks. -/
@[export eth_consensus_state_transition]
def stateTransitionExport (verifyProof : PyValue → Bool) (args : PyValue) :
    Result PyValue :=
  pyExport (stateTransitionOf (.leanVM verifyProof)) args

/-- The state that the upgrade to a fork makes of a state of the fork before, as SSZ bytes.

The preset, the configuration and the target fork are named by `str`.

The upgrades are those from Altair to PQ, each from the consensus fork before it.

The signature checks of the deposits at the upgrade to Gloas run unless the last argument is false.
-/
@[export eth_consensus_upgrade_state]
def upgradeStateExport (verifyProof : PyValue → Bool) (args : PyValue) :
    Result PyValue :=
  pyExport (upgradeStateOf (.leanVM verifyProof)) args

/-- The state after a signed block of a fork, from a state of that fork or an earlier one.

The state advances to the slot of the block and upgrades at each fork epoch on the way.

The fork epochs are those of the configuration, with its replacements.

The block must be of the fork that the state then has.

The preset, the configuration and both forks are named by `str`, each fork up to PQ.

The signature checks run unless the last argument is false.

From PQ EthLib checks leanXMSS signatures and the supplied verifier checks the proofs.

The execution layer accepts every payload, as in the vectors, which fix no answer for blocks. -/
@[export eth_consensus_state_transition_across]
def stateTransitionAcrossExport (verifyProof : PyValue → Bool) (args : PyValue) :
    Result PyValue :=
  pyExport (stateTransitionAcrossOf (.leanVM verifyProof)) args

/-- The state after signed blocks in order, as SSZ bytes, with each state root checked.

The preset, the configuration and the fork are named by `str`, and every block is of that fork.

The first block that fails stops the call with its error.

The signature checks run unless the last argument is false.

From PQ EthLib checks leanXMSS signatures and the supplied verifier checks the proofs.

The execution layer accepts every payload, as in the vectors, which fix no answer for blocks. -/
@[export eth_consensus_state_transitions]
def stateTransitionsExport (verifyProof : PyValue → Bool) (args : PyValue) :
    Result PyValue :=
  pyExport (stateTransitionsOf (.leanVM verifyProof)) args

/-- The state after signed blocks in order, as SSZ bytes, across the fork epochs on the way.

The state may be of the fork of the first block or of an earlier one.

Before each block, the state advances to the slot of the block and upgrades at each fork epoch.

Each block names its fork, which must be the fork that the state then has.

The preset, the configuration and every fork are named by `str`, each fork up to PQ.

The first block that fails stops the call with its error, as does a count of forks that differs.

The signature checks run unless the last argument is false.

From PQ EthLib checks leanXMSS signatures and the supplied verifier checks the proofs.

The execution layer accepts every payload, as in the vectors, which fix no answer for blocks. -/
@[export eth_consensus_state_transitions_across]
def stateTransitionsAcrossExport (verifyProof : PyValue → Bool) (args : PyValue) :
    Result PyValue :=
  pyExport (stateTransitionsAcrossOf (.leanVM verifyProof)) args

/-- The handler outcomes of each step of a fork choice case, from an anchor state and block.

Each input gives a nonempty list of outcomes.

An admitted block gives its admission, then its attestations and slashings.

A rejected block gives only its error.

A rejected handler changes nothing itself, and later handlers still run.

An invalid verdict still applies its removal, even when the step is rejected.

The arguments are the preset, the fork, the anchor state and the anchor block in SSZ, and the steps.

Then come whether the signature checks run, and replacements of values of the configuration.

From PQ EthLib checks leanXMSS signatures and the supplied verifier checks the proofs. -/
@[export eth_consensus_fork_choice]
def forkChoiceExport (verifyProof : PyValue → Bool) (args : PyValue) :
    Result PyValue :=
  pyExport (forkChoice (.leanVM verifyProof)) args

/-- From Bellatrix: whether a node is optimistic, after a run of fork choice steps.

The first seven arguments are those of the fork choice run.

Then come the optimistic roots, the root of the head of the node and the code of its status.

From PQ EthLib checks leanXMSS signatures and the supplied verifier checks the proofs. -/
@[export eth_consensus_is_optimistic_node]
def isOptimisticNodeExport (verifyProof : PyValue → Bool) (args : PyValue) :
    Result PyValue :=
  pyExport (isOptimisticNodeOf (.leanVM verifyProof)) args

/-- The root of the state after a block, to set as its state root, as 32 bytes.

The signature checks of the operations run unless the last argument is false.

From PQ EthLib checks leanXMSS signatures and the supplied verifier checks the proofs.

The execution layer accepts every payload, as in the vectors. -/
@[export eth_consensus_compute_new_state_root]
def computeNewStateRootExport (verifyProof : PyValue → Bool) (args : PyValue) :
    Result PyValue :=
  pyExport (computeNewStateRootOf (.leanVM verifyProof)) args

/-! ## The Beacon API and Builder API exports that read a store or check signatures -/

/-- The answer to each query, against the store after the steps of a fork choice case.

The arguments are the preset, the fork, the anchor state and the anchor block in SSZ, and the steps.

Then come whether the signature checks run, and the queries.

From PQ EthLib checks leanXMSS signatures and the supplied verifier checks the proofs. -/
@[export eth_consensus_api_resolve]
def apiResolveExport (verifyProof : PyValue → Bool) (args : PyValue) :
    Result PyValue :=
  pyExport (apiResolve (.leanVM verifyProof)) args

/-- The JSON response of the header endpoint for a signed block, as a `dict`.

The first arguments build the store as a fork choice case does.

The last argument is the SSZ bytes of the signed block.

From PQ EthLib checks leanXMSS signatures and the supplied verifier checks the proofs. -/
@[export eth_consensus_api_header]
def apiHeaderExport (verifyProof : PyValue → Bool) (args : PyValue) :
    Result PyValue :=
  pyExport (apiHeaderOf (.leanVM verifyProof)) args

/-- The JSON response of the headers endpoint, as a `dict`.

The first arguments build the store as a fork choice case does.

Then come the SSZ bytes of the signed headers that the node holds, the slot and the parent root.

From PQ EthLib checks leanXMSS signatures and the supplied verifier checks the proofs. -/
@[export eth_consensus_api_headers]
def apiHeadersExport (verifyProof : PyValue → Bool) (args : PyValue) :
    Result PyValue :=
  pyExport (apiHeadersOf (.leanVM verifyProof)) args

/-- The JSON response of the envelope endpoint, as a `dict`.

The first arguments build the store as a fork choice case does.

Then come the root of the block and the SSZ bytes of the signed envelope.

From PQ EthLib checks leanXMSS signatures and the supplied verifier checks the proofs. -/
@[export eth_consensus_api_payload_envelope]
def apiPayloadEnvelopeExport (verifyProof : PyValue → Bool) (args : PyValue) :
    Result PyValue :=
  pyExport (apiPayloadEnvelopeOf (.leanVM verifyProof)) args

/-- The SSZ body of the envelope answer, as `bytes`.

The arguments are those of the JSON answer.

From PQ EthLib checks leanXMSS signatures and the supplied verifier checks the proofs. -/
@[export eth_consensus_api_payload_envelope_ssz]
def apiPayloadEnvelopeSszExport (verifyProof : PyValue → Bool) (args : PyValue) :
    Result PyValue :=
  pyExport (apiPayloadEnvelopeSszOf (.leanVM verifyProof)) args

/-- The JSON response of the attestation data endpoint, as a `dict`.

The first arguments build the store as a fork choice case does.

Then come the roots not yet verified, the slot and the committee index.

From PQ EthLib checks leanXMSS signatures and the supplied verifier checks the proofs. -/
@[export eth_consensus_api_attestation_data]
def apiAttestationDataExport (verifyProof : PyValue → Bool) (args : PyValue) :
    Result PyValue :=
  pyExport (apiAttestationDataOf (.leanVM verifyProof)) args

/-- The JSON response of the payload attestation data endpoint, as a `dict`, or None for 204.

The first arguments build the store as a fork choice case does.

Then come the slot, and whether the payload and its blob data were seen.

From PQ EthLib checks leanXMSS signatures and the supplied verifier checks the proofs. -/
@[export eth_consensus_api_payload_attestation_data]
def apiPayloadAttestationDataExport (verifyProof : PyValue → Bool) (args : PyValue) :
    Result PyValue :=
  pyExport (apiPayloadAttestationDataOf (.leanVM verifyProof)) args

/-- The JSON response of the syncing endpoint, as a `dict`.

The first arguments build the store as a fork choice case does.

Then come the roots not yet verified, the syncing flag and the offline flag.

Last come replacements of the configuration, or None.

From PQ EthLib checks leanXMSS signatures and the supplied verifier checks the proofs. -/
@[export eth_consensus_api_syncing]
def apiSyncingExport (verifyProof : PyValue → Bool) (args : PyValue) :
    Result PyValue :=
  pyExport (apiSyncingOf (.leanVM verifyProof)) args

/-- The verdict on the status of a peer: the arguments of a fork choice case come first.

Then come replacements of the configuration or None, the local fork digest, and the status fields.

An argument of the wrong shape has code 0.

From PQ leanVM checks the signatures, and the supplied verifier checks the proofs. -/
@[export eth_consensus_status_verdict]
def statusVerdictExport (verifyProof : PyValue → Bool) (args : PyValue) : Result PyValue :=
  pyExport (statusVerdictOf (.leanVM verifyProof)) args

/-- The JSON response of the fork choice endpoint, as a `dict`.

The first arguments build the store as a fork choice case does.

Then come the roots not yet verified, and replacements of the configuration or None.

From PQ EthLib checks leanXMSS signatures and the supplied verifier checks the proofs. -/
@[export eth_consensus_api_fork_choice]
def apiForkChoiceExport (verifyProof : PyValue → Bool) (args : PyValue) :
    Result PyValue :=
  pyExport (apiForkChoiceOf (.leanVM verifyProof)) args

/-- The JSON response of the heads endpoint, as a `dict`.

The first arguments build the store as a fork choice case does.

Then come the roots not yet verified, and replacements of the configuration or None.

From PQ EthLib checks leanXMSS signatures and the supplied verifier checks the proofs. -/
@[export eth_consensus_api_chain_heads]
def apiChainHeadsExport (verifyProof : PyValue → Bool) (args : PyValue) :
    Result PyValue :=
  pyExport (apiChainHeadsOf (.leanVM verifyProof)) args

/-- The events of the fork choice between two stores of a case.

The first arguments build the store as a fork choice case does.

Next comes the number of first steps that the earlier store takes.

Then come the genesis root, and the roots of the blocks whose payload is not yet verified.

Last come replacements of the configuration, or None.

From PQ EthLib checks leanXMSS signatures and the supplied verifier checks the proofs. -/
@[export eth_consensus_api_chain_events]
def apiChainEventsExport (verifyProof : PyValue → Bool) (args : PyValue) :
    Result PyValue :=
  pyExport (apiChainEventsOf (.leanVM verifyProof)) args

/-- The event of the last run of the fast confirmation rule in a case that passed.

The first arguments build the store as a fork choice case does.

Then come replacements of the configuration, or None.

The slot of the clock is that of the store at the run.

A case with no run that passed gives code 0.

From PQ EthLib checks leanXMSS signatures and the supplied verifier checks the proofs. -/
@[export eth_consensus_api_fast_confirmation_event]
def apiFastConfirmationEventExport (verifyProof : PyValue → Bool) (args : PyValue) :
    Result PyValue :=
  pyExport (apiFastConfirmationEventOf (.leanVM verifyProof)) args

/-- The status of a request that submits a full signed beacon block: 202 when valid, else 400.

The arguments are the name of the preset, the fork, the state and the signed block.

From PQ EthLib checks leanXMSS signatures and the supplied verifier checks the proofs. -/
@[export eth_consensus_submit_signed_block_status]
def submitSignedBlockStatusExport (verifyProof : PyValue → Bool) (args : PyValue) :
    Result PyValue :=
  pyExport (submitSignedBlockStatusOf (.leanVM verifyProof)) args

/-- From Gloas: None when a proposer accepts a fetched bid, or the name of the rule that refuses it.

The arguments start with a fork choice case, whose steps build the proposer's store.

Then come replacements of the configuration of the preset, the state and the requested parent hash.

Then come the preferences that the proposer knows, and the gas limit and requests of the parent.

The signed bid comes last.

Bytes that do not decode have code 0, and a value that cannot be read keeps its own code.

From PQ EthLib checks leanXMSS signatures and the supplied verifier checks the proofs. -/
@[export eth_consensus_validate_bid]
def validateBidExport (verifyProof : PyValue → Bool) (args : PyValue) :
    Result PyValue :=
  pyExport (validateBidOf (.leanVM verifyProof)) args

end EthLib.Consensus.Exports

namespace EthLib.Engine.Exports

open EthLib.Exports (Result PyValue pyExport)
open EthLib.Consensus.Exports

/-- Validate the messages of a topic in turn, against the store of an anchor and later blocks.

The arguments are the names of the preset and the fork, the anchor state and the anchor block.

Then come the later blocks, the finalized checkpoint or none, the topic and the messages.

Then come replacements of values of the configuration, and whether the signature checks run.

Every topic that the fork of the case carries is specified here up to PQ, but the light client's.

From PQ EthLib checks leanXMSS signatures and the supplied verifier checks the proofs. -/
@[export eth_consensus_gossip_validation]
def gossipValidationExport (verifyProof : PyValue → Bool) (args : PyValue) :
    Result PyValue :=
  pyExport (gossipValidationOf (.leanVM verifyProof) envelopeBlockHash) args

/-- Answer the requests to pool and publish endpoints in turn.

The arguments are the names of the preset and the fork, the anchor state and the anchor block.

Then come the later blocks, the finalized checkpoint or none, and the requests.

Then come replacements of values of the configuration, and whether the signature checks run.

Each answer gives its status code, the position and the message of each item that failed.

It also gives the events of the request, each as the name of its topic and its JSON data.

From PQ EthLib checks leanXMSS signatures and the supplied verifier checks the proofs. -/
@[export eth_consensus_api_post]
def apiPostExport (verifyProof : PyValue → Bool) (args : PyValue) :
    Result PyValue :=
  pyExport (apiPostOf (.leanVM verifyProof) envelopeBlockHash) args

/-- From Gloas to PQ: the forkchoice update of a proposer, as the value of its JSON.

The arguments are the preset, the fork, the anchor state and the anchor block, and the steps.

Then come the head root and status, the state, the safe hash and the fee recipient.

Then come the target gas limit and the custody columns in SSZ, or `None`.

Last come whether the signature checks run, and configuration replacements.

The finalized hash is that of the store.

From PQ EthLib checks leanXMSS signatures and the supplied verifier checks the proofs. -/
@[export eth_engine_prepare_execution_payload_gloas]
def prepareExecutionPayloadGloasExport (verifyProof : PyValue → Bool) (args : PyValue) :
    Result PyValue :=
  pyExport (preparePayloadOnStore (.leanVM verifyProof)) args

/-- From Bellatrix to PQ: the 32 bytes of the finalized block hash of a store.

The arguments are the preset, the fork, the anchor state and the anchor block, and the steps.

Then come whether the signature checks run, and replacements of values of the configuration.

From PQ EthLib checks leanXMSS signatures and the supplied verifier checks the proofs. -/
@[export eth_engine_finalized_execution_block_hash]
def finalizedExecutionBlockHashExport (verifyProof : PyValue → Bool) (args : PyValue) :
    Result PyValue :=
  pyExport (finalizedExecutionBlockHashOf (.leanVM verifyProof)) args

/-- Gloas: the event of the payload attributes of a proposer.

The arguments are the preset, the fork, the anchor state and the anchor block, and the steps.

Then come the head root and status, the state, the safe hash, the fee recipient and the gas target.

Last come whether the signature checks run, and replacements of the configuration.

The finalized hash is that of the store.

The checks are those of the other exports on a store, which check BLS signatures before PQ. -/
@[export eth_engine_payload_attributes_event_gloas]
def payloadAttributesEventGloasExport (verifyProof : PyValue → Bool) (args : PyValue) :
    Result PyValue :=
  pyExport (payloadAttributesEventGloasOf (.leanVM verifyProof)) args

/-- Answer requests from the chain that the arguments build, with the testing methods.

The arguments are those of the export that answers the other methods.

A block that does not decode or fails its transition has the code of its block error.

Proof frames use the leanSPHINCS check of EIP-8141.

Any other bad input has code 0. -/
@[export eth_rpc_serve_testing]
def serveTestingExport (args : PyValue) : Result PyValue :=
  pyExport (serveTestingOf Execution.Evm.Exports.leanSphincsChecks) args

end EthLib.Engine.Exports
