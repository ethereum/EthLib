module

public import EthLib.Cryptography.Exports.LeanXmss
public import EthLib.Execution.Exports.LeanSphincs
public import EthLib.Consensus.Exports.BeaconApiBlocks
public import EthLib.Consensus.Exports.BeaconApiChainEvents
public import EthLib.Consensus.Exports.BeaconApiDebug
public import EthLib.Consensus.Exports.BeaconApiPost
public import EthLib.Consensus.Exports.BeaconApiSyncing
public import EthLib.Consensus.Exports.BeaconApiValidatorData
public import EthLib.Consensus.Exports.BuilderApi
public import EthLib.Consensus.Exports.ForkChoice
public import EthLib.Consensus.Exports.HonestProposer
public import EthLib.Consensus.Exports.OptimisticSync
public import EthLib.Consensus.Exports.Transition
public import EthLib.Engine.ExecutionEngine
public import EthLib.Engine.Exports.BeaconApiEvents
public import EthLib.Engine.Exports.PreparePayload

/-!
# `Exports.LeanVM`

The root of the C exports that import leanVM, and the consensus exports that check signatures.

Those include the answers of the Beacon API that read the store of a fork choice case.

They also include the check of a fetched bid and the submission of a full block to a builder.

They also include the forkchoice update of a proposer and the finalized block hash of a store.

They also include the event of the payload attributes of a proposer at Gloas, on a store.

Those exports check BLS signatures before PQ, and from PQ leanXMSS signatures with leanVM.

leanVM gives no check of the bytes of a STARK proof, so they accept every proof.

The aggregate is then an abstract relation: the bytes of a proof that is not empty go unchecked.

Every export here accepts PQ, except that event, which the Beacon API gives only before Heze.

At PQ the upgrade checks no signature, and the other exports run the leanXMSS check.

Gossip validation and the publish endpoints need the block hash of an execution header.

So the module sits among the Engine exports, which may import both layers.
-/

@[expose] public section

namespace EthLib.Consensus

/-- The checks of the bindings: those of BLS, with leanVM's leanXMSS verification from PQ.

They accept every STARK proof, since leanVM gives no check of its bytes. -/
def SignatureChecks.leanVM : SignatureChecks :=
  { SignatureChecks.bls with xmss := Cryptography.Xmss.XMSSChecks.leanVM fun _ _ => true }

end EthLib.Consensus

namespace EthLib.Consensus.Exports

open EthLib.Exports (Result PyValue pyExport)

/-- The state after a block operation of a handler of the vectors, as SSZ bytes.

The preset, the configuration and the fork are named by `str`, and the handler too.

The signature checks run unless the verify flag is false.

From PQ the checks verify leanXMSS signatures with leanVM, and accept every STARK proof.

The last argument is the answer of the execution layer to a payload. -/
@[export eth_consensus_process_operation]
def processOperationExport (args : PyValue) : Result PyValue :=
  pyExport (processOperationOf .leanVM) args

/-- The state after a signed block, as SSZ bytes, with the signature and the state root checked.

The preset, the configuration and the fork are named by `str`.

The signature checks run unless the last argument is false.

From PQ the checks verify leanXMSS signatures with leanVM, and accept every STARK proof.

The execution layer accepts every payload, as in the vectors, which fix no answer for blocks. -/
@[export eth_consensus_state_transition]
def stateTransitionExport (args : PyValue) : Result PyValue :=
  pyExport (stateTransitionOf .leanVM) args

/-- The state that the upgrade to a fork makes of a state of the fork before, as SSZ bytes.

The preset, the configuration and the target fork are named by `str`.

The upgrades are those from Altair to PQ, each from the consensus fork before it.

The signature checks of the deposits at the upgrade to Gloas run unless the last argument is false.
-/
@[export eth_consensus_upgrade_state]
def upgradeStateExport (args : PyValue) : Result PyValue :=
  pyExport (upgradeStateOf .leanVM) args

/-- The state after a signed block of a fork, from a state of that fork or an earlier one.

The state advances to the slot of the block and upgrades at each fork epoch on the way.

The fork epochs are those of the configuration, with its replacements.

The block must be of the fork that the state then has.

The preset, the configuration and both forks are named by `str`, each fork up to PQ.

The signature checks run unless the last argument is false.

From PQ the checks verify leanXMSS signatures with leanVM, and accept every STARK proof.

The execution layer accepts every payload, as in the vectors, which fix no answer for blocks. -/
@[export eth_consensus_state_transition_across]
def stateTransitionAcrossExport (args : PyValue) : Result PyValue :=
  pyExport (stateTransitionAcrossOf .leanVM) args

/-- The state after signed blocks in order, as SSZ bytes, with each state root checked.

The preset, the configuration and the fork are named by `str`, and every block is of that fork.

The first block that fails stops the call with its error.

The signature checks run unless the last argument is false.

From PQ the checks verify leanXMSS signatures with leanVM, and accept every STARK proof.

The execution layer accepts every payload, as in the vectors, which fix no answer for blocks. -/
@[export eth_consensus_state_transitions]
def stateTransitionsExport (args : PyValue) : Result PyValue :=
  pyExport (stateTransitionsOf .leanVM) args

/-- The state after signed blocks in order, as SSZ bytes, across the fork epochs on the way.

The state may be of the fork of the first block or of an earlier one.

Before each block, the state advances to the slot of the block and upgrades at each fork epoch.

Each block names its fork, which must be the fork that the state then has.

The preset, the configuration and every fork are named by `str`, each fork up to PQ.

The first block that fails stops the call with its error, as does a count of forks that differs.

The signature checks run unless the last argument is false.

From PQ the checks verify leanXMSS signatures with leanVM, and accept every STARK proof.

The execution layer accepts every payload, as in the vectors, which fix no answer for blocks. -/
@[export eth_consensus_state_transitions_across]
def stateTransitionsAcrossExport (args : PyValue) : Result PyValue :=
  pyExport (stateTransitionsAcrossOf .leanVM) args

/-- The handler outcomes of each step of a fork choice case, from an anchor state and block.

Each input gives a nonempty list of outcomes.

An admitted block gives its admission, then its attestations and slashings.

A rejected block gives only its error.

A rejected handler changes nothing itself, and later handlers still run.

An invalid verdict still applies its removal, even when the step is rejected.

The arguments are the preset, the fork, the anchor state and the anchor block in SSZ, and the steps.

Then come whether the signature checks run, and replacements of values of the configuration.

From PQ the checks verify leanXMSS signatures with leanVM, and accept every STARK proof. -/
@[export eth_consensus_fork_choice]
def forkChoiceExport (args : PyValue) : Result PyValue :=
  pyExport (forkChoice .leanVM) args

/-- From Bellatrix: whether a node is optimistic, after a run of fork choice steps.

The first seven arguments are those of the fork choice run.

Then come the optimistic roots, the root of the head of the node and the code of its status.

From PQ the checks verify leanXMSS signatures with leanVM, and accept every STARK proof. -/
@[export eth_consensus_is_optimistic_node]
def isOptimisticNodeExport (args : PyValue) : Result PyValue :=
  pyExport (isOptimisticNodeOf .leanVM) args

/-- The root of the state after a block, to set as its state root, as 32 bytes.

The signature checks of the operations run unless the last argument is false.

From PQ the checks verify leanXMSS signatures with leanVM, and accept every STARK proof.

The execution layer accepts every payload, as in the vectors. -/
@[export eth_consensus_compute_new_state_root]
def computeNewStateRootExport (args : PyValue) : Result PyValue :=
  pyExport (computeNewStateRootOf .leanVM) args

/-! ## The Beacon API and Builder API exports that read a store or check signatures -/

/-- The answer to each query, against the store after the steps of a fork choice case.

The arguments are the preset, the fork, the anchor state and the anchor block in SSZ, and the steps.

Then come whether the signature checks run, and the queries.

From PQ the checks verify leanXMSS signatures with leanVM, and accept every STARK proof. -/
@[export eth_consensus_api_resolve]
def apiResolveExport (args : PyValue) : Result PyValue :=
  pyExport (apiResolve .leanVM) args

/-- The JSON response of the header endpoint for a signed block, as a `dict`.

The first arguments build the store as a fork choice case does.

The last argument is the SSZ bytes of the signed block.

From PQ the checks verify leanXMSS signatures with leanVM, and accept every STARK proof. -/
@[export eth_consensus_api_header]
def apiHeaderExport (args : PyValue) : Result PyValue :=
  pyExport (apiHeaderOf .leanVM) args

/-- The JSON response of the headers endpoint, as a `dict`.

The first arguments build the store as a fork choice case does.

Then come the SSZ bytes of the signed headers that the node holds, the slot and the parent root.

From PQ the checks verify leanXMSS signatures with leanVM, and accept every STARK proof. -/
@[export eth_consensus_api_headers]
def apiHeadersExport (args : PyValue) : Result PyValue :=
  pyExport (apiHeadersOf .leanVM) args

/-- The JSON response of the envelope endpoint, as a `dict`.

The first arguments build the store as a fork choice case does.

Then come the root of the block and the SSZ bytes of the signed envelope.

From PQ the checks verify leanXMSS signatures with leanVM, and accept every STARK proof. -/
@[export eth_consensus_api_payload_envelope]
def apiPayloadEnvelopeExport (args : PyValue) : Result PyValue :=
  pyExport (apiPayloadEnvelopeOf .leanVM) args

/-- The SSZ body of the envelope answer, as `bytes`.

The arguments are those of the JSON answer.

From PQ the checks verify leanXMSS signatures with leanVM, and accept every STARK proof. -/
@[export eth_consensus_api_payload_envelope_ssz]
def apiPayloadEnvelopeSszExport (args : PyValue) : Result PyValue :=
  pyExport (apiPayloadEnvelopeSszOf .leanVM) args

/-- The JSON response of the attestation data endpoint, as a `dict`.

The first arguments build the store as a fork choice case does.

Then come the roots not yet verified, the slot and the committee index.

From PQ the checks verify leanXMSS signatures with leanVM, and accept every STARK proof. -/
@[export eth_consensus_api_attestation_data]
def apiAttestationDataExport (args : PyValue) : Result PyValue :=
  pyExport (apiAttestationDataOf .leanVM) args

/-- The JSON response of the payload attestation data endpoint, as a `dict`, or None for 204.

The first arguments build the store as a fork choice case does.

Then come the slot, and whether the payload and its blob data were seen.

From PQ the checks verify leanXMSS signatures with leanVM, and accept every STARK proof. -/
@[export eth_consensus_api_payload_attestation_data]
def apiPayloadAttestationDataExport (args : PyValue) : Result PyValue :=
  pyExport (apiPayloadAttestationDataOf .leanVM) args

/-- The JSON response of the syncing endpoint, as a `dict`.

The first arguments build the store as a fork choice case does.

Then come the roots not yet verified, the syncing flag and the offline flag.

Last come replacements of the configuration, or None.

From PQ the checks verify leanXMSS signatures with leanVM, and accept every STARK proof. -/
@[export eth_consensus_api_syncing]
def apiSyncingExport (args : PyValue) : Result PyValue :=
  pyExport (apiSyncingOf .leanVM) args

/-- The JSON response of the fork choice endpoint, as a `dict`.

The first arguments build the store as a fork choice case does.

Then come the roots not yet verified, and replacements of the configuration or None.

From PQ the checks verify leanXMSS signatures with leanVM, and accept every STARK proof. -/
@[export eth_consensus_api_fork_choice]
def apiForkChoiceExport (args : PyValue) : Result PyValue :=
  pyExport (apiForkChoiceOf .leanVM) args

/-- The JSON response of the heads endpoint, as a `dict`.

The first arguments build the store as a fork choice case does.

Then come the roots not yet verified, and replacements of the configuration or None.

From PQ the checks verify leanXMSS signatures with leanVM, and accept every STARK proof. -/
@[export eth_consensus_api_chain_heads]
def apiChainHeadsExport (args : PyValue) : Result PyValue :=
  pyExport (apiChainHeadsOf .leanVM) args

/-- The events of the fork choice between two stores of a case.

The first arguments build the store as a fork choice case does.

Next comes the number of first steps that the earlier store takes.

Then come the genesis root, and the roots of the blocks whose payload is not yet verified.

Last come replacements of the configuration, or None.

From PQ the checks verify leanXMSS signatures with leanVM, and accept every STARK proof. -/
@[export eth_consensus_api_chain_events]
def apiChainEventsExport (args : PyValue) : Result PyValue :=
  pyExport (apiChainEventsOf .leanVM) args

/-- The event of the last run of the fast confirmation rule in a case that passed.

The first arguments build the store as a fork choice case does.

Then come replacements of the configuration, or None.

The slot of the clock is that of the store at the run.

A case with no run that passed gives code 0.

From PQ the checks verify leanXMSS signatures with leanVM, and accept every STARK proof. -/
@[export eth_consensus_api_fast_confirmation_event]
def apiFastConfirmationEventExport (args : PyValue) : Result PyValue :=
  pyExport (apiFastConfirmationEventOf .leanVM) args

/-- The status of a request that submits a full signed beacon block: 202 when valid, else 400.

The arguments are the name of the preset, the fork, the state and the signed block.

From PQ the checks verify leanXMSS signatures with leanVM, and accept every STARK proof. -/
@[export eth_consensus_submit_signed_block_status]
def submitSignedBlockStatusExport (args : PyValue) : Result PyValue :=
  pyExport (submitSignedBlockStatusOf .leanVM) args

/-- From Gloas: None when a proposer accepts a fetched bid, or the name of the rule that refuses it.

The arguments start with a fork choice case, whose steps build the proposer's store.

Then come replacements of the configuration of the preset, the state and the requested parent hash.

Then come the preferences that the proposer knows, and the gas limit and requests of the parent.

The signed bid comes last.

Bytes that do not decode have code 0, and a value that cannot be read keeps its own code.

From PQ the checks verify leanXMSS signatures with leanVM, and accept every STARK proof. -/
@[export eth_consensus_validate_bid]
def validateBidExport (args : PyValue) : Result PyValue :=
  pyExport (validateBidOf .leanVM) args

end EthLib.Consensus.Exports

namespace EthLib.Engine.Exports

open EthLib.Exports (Result PyValue pyExport)
open EthLib.Consensus.Exports

/-- Validate the messages of a topic in turn, against the store of an anchor and later blocks.

The arguments are the names of the preset and the fork, the anchor state and the anchor block.

Then come the later blocks, the finalized checkpoint or none, the topic and the messages.

Then come replacements of values of the configuration, and whether the signature checks run.

Every topic that the fork of the case carries is specified here up to PQ, but the light client's.

From PQ the checks verify leanXMSS signatures with leanVM, and accept every STARK proof. -/
@[export eth_consensus_gossip_validation]
def gossipValidationExport (args : PyValue) : Result PyValue :=
  pyExport (gossipValidationOf .leanVM envelopeBlockHash) args

/-- Answer the requests to pool and publish endpoints in turn.

The arguments are the names of the preset and the fork, the anchor state and the anchor block.

Then come the later blocks, the finalized checkpoint or none, and the requests.

Then come replacements of values of the configuration, and whether the signature checks run.

Each answer gives its status code, the position and the message of each item that failed.

It also gives the events of the request, each as the name of its topic and its JSON data.

From PQ the checks verify leanXMSS signatures with leanVM, and accept every STARK proof. -/
@[export eth_consensus_api_post]
def apiPostExport (args : PyValue) : Result PyValue :=
  pyExport (apiPostOf .leanVM envelopeBlockHash) args

/-- From Gloas to PQ: the forkchoice update of a proposer, as the value of its JSON.

The arguments are the preset, the fork, the anchor state and the anchor block, and the steps.

Then come the head root and status, the state, the safe hash and the fee recipient.

Then come the target gas limit and the custody columns in SSZ, or `None`.

Last come whether the signature checks run, and configuration replacements.

The finalized hash is that of the store.

From PQ the checks verify leanXMSS signatures with leanVM, and accept every STARK proof. -/
@[export eth_engine_prepare_execution_payload_gloas]
def prepareExecutionPayloadGloasExport (args : PyValue) : Result PyValue :=
  pyExport (preparePayloadOnStore .leanVM) args

/-- From Bellatrix to PQ: the 32 bytes of the finalized block hash of a store.

The arguments are the preset, the fork, the anchor state and the anchor block, and the steps.

Then come whether the signature checks run, and replacements of values of the configuration.

From PQ the checks verify leanXMSS signatures with leanVM, and accept every STARK proof. -/
@[export eth_engine_finalized_execution_block_hash]
def finalizedExecutionBlockHashExport (args : PyValue) : Result PyValue :=
  pyExport (finalizedExecutionBlockHashOf .leanVM) args

/-- Gloas: the event of the payload attributes of a proposer.

The arguments are the preset, the fork, the anchor state and the anchor block, and the steps.

Then come the head root and status, the state, the safe hash, the fee recipient and the gas target.

Last come whether the signature checks run, and replacements of the configuration.

The finalized hash is that of the store.

The checks are those of the other exports on a store, which check BLS signatures before PQ. -/
@[export eth_engine_payload_attributes_event_gloas]
def payloadAttributesEventGloasExport (args : PyValue) : Result PyValue :=
  pyExport (payloadAttributesEventGloasOf .leanVM) args

end EthLib.Engine.Exports
