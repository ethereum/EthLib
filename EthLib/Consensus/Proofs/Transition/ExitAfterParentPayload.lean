module

public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
public import EthLib.Consensus.Proofs.Transition.Invariants

/-!
# Proofs: from Gloas, a block cannot exit a validator already exiting after the parent payload

From Gloas a block applies the requests of its parent payload before its operations ([EIP-7732]).

A full withdrawal request, or a consolidation of two distinct validators, can start an exit.

No step of the block before its voluntary exits clears an exit epoch.

So a voluntary exit of the same block for that validator fails, and the block fails with it.

A proposer must therefore check its exits against the state after the parent payload.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#state-transition
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state : BeaconState preset fork}

/-- A voluntary exit fails for a validator whose exit has already started. -/
theorem processVoluntaryExit_ne_ok_of_exiting {signed : SignedVoluntaryExit}
    {validator : Validator}
    -- The registry holds `validator` at the index of the exit.
    (found : state.validators.data[signed.message.validatorIndex.toNat]? = some validator)
    -- Its exit epoch is set.
    (exiting : validator.exitEpoch ≠ FAR_FUTURE_EPOCH)
    (after : BeaconState preset fork) :
    -- The voluntary exit fails.
    processVoluntaryExit config checks state signed ≠ .ok after := by
  intro computed
  obtain ⟨other, otherFound, -, far, -⟩ := processVoluntaryExit_checks computed
  rw [getValidator_eq_ok_iff, found] at otherFound
  cases otherFound
  exact exiting far

/-- From Gloas, a block fails when it exits a validator already exiting after the parent payload.

This covers an exit started by a full withdrawal or a consolidation in the parent payload. -/
theorem processBlock_ne_ok_of_exiting_after_parent (gloas : .glamsterdam ≤ fork)
    {block : BeaconBlock preset fork} {parented : BeaconState preset fork} {validator : Validator}
    -- The parent payload takes the state before the block to `parented`.
    (parentOk : processParentExecutionPayload config checks state gloas block.body = .ok parented)
    -- The block carries the voluntary exit `signed`.
    {signed : SignedVoluntaryExit} (member : signed ∈ block.body.voluntaryExits.data)
    -- After the parent payload, the validator of the exit is `validator`.
    (found : parented.validators.data[signed.message.validatorIndex.toNat]? = some validator)
    -- Its exit epoch is set.
    (exiting : validator.exitEpoch ≠ FAR_FUTURE_EPOCH)
    (after : BeaconState preset fork) :
    -- The block fails.
    processBlock config checks engine state block ≠ .ok after := by
  intro computed
  obtain ⟨run, -⟩ := processBlock_ok computed
  -- The run starts from the same state after the parent payload.
  have same : run.input.parented = parented :=
    Except.ok.inj ((run.input.parentedOk gloas).symm.trans parentOk)
  -- The steps before the operations keep the exit epoch of the validator.
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) gloas
  subst same
  have executed : RegistryLifecycle run.input.headed run.input.executed :=
    .of_data (congrArg (·.data)
      (processBlockExecution_validators (run.input.executedOk bellatrix)))
  -- From Heze the block skips the Eth1 vote.
  have voted : RegistryLifecycle run.input.revealed run.input.result := by
    by_cases early : fork < .heze
    · exact registryLifecycle_processEth1Data (run.input.votedOk early)
    · rw [StateBeforeOperationsRun.result, run.input.votedSkipped (Nat.le_of_not_lt early)]
      exact RegistryLifecycle.refl _
  have before : RegistryLifecycle run.input.parented run.input.result :=
    (registryLifecycle_processBlockHeader run.input.headedOk).trans <| executed.trans <|
      (registryLifecycle_processRandao run.input.revealedOk).trans voted
  -- The operations run the slashings and the attestations, then the exits.
  have operated := run.operatedOk
  simp only [processOperations, gloas, ↓reduceDIte] at operated
  unfold processOperationsGloas at operated
  simp only [bind_ok_iff] at operated
  obtain ⟨proposed, proposedOk, slashed, slashedOk, attested, attestedOk, exited, exitedOk,
    -⟩ := operated
  have slashings : RegistryLifecycle run.input.result attested :=
    (RegistryLifecycle.foldlM (fun _ _ _ ok => registryLifecycle_processProposerSlashing ok)
      (by rw [Array.foldlM_toList]; exact proposedOk)).trans <|
    (RegistryLifecycle.foldlM (fun _ _ _ ok => registryLifecycle_processAttesterSlashing ok)
      (by rw [Array.foldlM_toList]; exact slashedOk)).trans <|
    RegistryLifecycle.foldlM (fun _ _ _ ok => registryLifecycle_processAttestation ok)
      (by rw [Array.foldlM_toList]; exact attestedOk)
  -- The exit runs at the state that the earlier exits of the block leave.
  rw [← Array.foldlM_toList] at exitedOk
  obtain ⟨pre, -, turn, stepped, -, preOk, stepOk⟩ :=
    foldlM_ok_of_mem (Array.mem_def.mp member) exitedOk
  have earlier : RegistryLifecycle attested turn :=
    RegistryLifecycle.foldlM (fun _ _ _ ok => registryLifecycle_processVoluntaryExit ok) preOk
  -- There the validator still has the exit epoch that the parent payload left.
  obtain ⟨later, laterFound, life⟩ :=
    (before.trans (slashings.trans earlier)).validators _ _ found
  exact processVoluntaryExit_ne_ok_of_exiting laterFound
    (by rw [life.exitEpoch exiting]; exact exiting) stepped stepOk
