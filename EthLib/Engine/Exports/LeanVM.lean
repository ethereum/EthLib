module

public import EthLib.Cryptography.Exports.LeanXmss
public import EthLib.Execution.Exports.LeanSphincs
public import EthLib.Consensus.Exports.BeaconApiPost
public import EthLib.Consensus.Exports.ForkChoice
public import EthLib.Consensus.Exports.HonestProposer
public import EthLib.Consensus.Exports.OptimisticSync
public import EthLib.Consensus.Exports.Transition
public import EthLib.Engine.ExecutionEngine

/-!
# `Exports.LeanVM`

The root of the C exports that import leanVM, and the consensus exports that check signatures.

Those exports check BLS signatures before PQ, and from PQ leanXMSS signatures with leanVM.

leanVM gives no check of the bytes of a STARK proof, so they accept every proof.

The aggregate is then an abstract relation: the bytes of a proof that is not empty go unchecked.

Every export here accepts PQ.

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

end EthLib.Engine.Exports
