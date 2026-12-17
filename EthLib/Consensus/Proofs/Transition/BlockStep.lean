module

public import EthLib.Consensus.Proofs.Transition.Invariants

/-!
# Relations through a block

A relation preserved by each stage of a block holds across the block.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- Relations for the steps that lead to the input of the block operations. -/
structure BlockInputLaws (config : Config) (checks : SignatureChecks)
    (R : BeaconState preset fork → BeaconState preset fork → Prop) : Prop where
  refl : ∀ s, R s s
  trans : ∀ {s t u}, R s t → R t u → R s u
  parentPayload : ∀ {s t} {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork},
    processParentExecutionPayload config checks s gloas body = .ok t → R s t
  header : ∀ {s t} {block : BeaconBlock preset fork},
    processBlockHeader s block = .ok t → R s t
  execution : ∀ {s t} {bellatrix : .bellatrix ≤ fork}
    {engine : ExecutionEngine preset fork} {body : BeaconBlockBody preset fork},
    processBlockExecution config checks engine s body bellatrix = .ok t → R s t
  randao : ∀ {s t} {body : BeaconBlockBody preset fork},
    processRandao config checks s body = .ok t → R s t
  eth1 : ∀ {s t} {before : fork < .hegota} {body : BeaconBlockBody preset fork},
    processEth1Data before s body = .ok t → R s t

/-- The input of the operations follows the relation from the state before the block. -/
theorem BlockInputLaws.walk {R : BeaconState preset fork → BeaconState preset fork → Prop}
    (laws : BlockInputLaws config checks R) {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork}
    (started : OperationsInput config checks engine state block after) : R state after :=
  started.step_of R laws.refl (fun one two => laws.trans one two)
    (fun _ ok => laws.parentPayload ok) (fun ok => laws.header ok)
    (fun _ ok => laws.execution ok) (fun ok => laws.randao ok) (fun _ ok => laws.eth1 ok)

/-- Relations for slashings, attestations, deposits, exits and credential changes. -/
structure BlockPreRequestLaws (config : Config) (checks : SignatureChecks)
    (R : BeaconState preset fork → BeaconState preset fork → Prop) : Prop where
  refl : ∀ s, R s s
  trans : ∀ {s t u}, R s t → R t u → R s u
  proposerSlashing : ∀ {s t} {slashing : ProposerSlashing},
    processProposerSlashing config checks s slashing = .ok t → R s t
  attesterSlashing : ∀ {s t} {slashing : AttesterSlashing preset fork},
    processAttesterSlashing config checks s slashing = .ok t → R s t
  attestation : ∀ {s t} {parentSlot : Slot} {attestation : Attestation preset fork},
    processAttestation config checks s parentSlot attestation = .ok t → R s t
  deposit : ∀ {s t} {before : fork < .hegota} {deposit : Deposit},
    processDeposit config checks before s deposit = .ok t → R s t
  initiateValidatorExit : ∀ {s t} {index : ValidatorIndex},
    initiateValidatorExit config s index = .ok t → R s t
  setValidatorAt : ∀ {s t position} {old new : Validator} {address : ExecutionAddress},
    getValidatorAt s position = .ok old →
    s.setValidatorAt position new = .ok t →
    old.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0] →
    new = { old with withdrawalCredentials := eth1WithdrawalCredentials address } → R s t

/-- Relations for all block operations, with the execution requests from Electra to Fulu. -/
structure BlockOperationLaws (config : Config) (checks : SignatureChecks)
    (R : BeaconState preset fork → BeaconState preset fork → Prop) : Prop
    extends BlockPreRequestLaws config checks R where
  executionRequests : ∀ {s t} {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam},
    processExecutionRequests config s body electra = .ok t → R s t

private theorem operations_first_folds_of
    -- A relation between two states.
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    -- The relation is reflexive.
    (refl : ∀ s, R s s)
    -- The relation is transitive.
    (trans : ∀ {s t u}, R s t → R t u → R s u)
    -- A successful proposer slashing keeps the relation.
    (proposer : ∀ {s t} {slashing : ProposerSlashing},
      processProposerSlashing config checks s slashing = .ok t → R s t)
    -- A successful attester slashing keeps the relation.
    (attester : ∀ {s t} {slashing : AttesterSlashing preset fork},
      processAttesterSlashing config checks s slashing = .ok t → R s t)
    -- A successful attestation keeps the relation.
    (attestation : ∀ {s t} {parentSlot : Slot} {attestation : Attestation preset fork},
      processAttestation config checks s parentSlot attestation = .ok t → R s t)
    -- A block body `body`, the slot `parentSlot` of its parent, and the states after the folds.
    {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    {proposers slashings attested : BeaconState preset fork}
    -- The proposer slashings of the body take `state` to `proposers`.
    (proposerOk : body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) state = .ok proposers)
    -- The attester slashings take `proposers` to `slashings`.
    (attesterOk : body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposers = .ok slashings)
    -- The attestations take `slashings` to `attested`.
    (attestedOk : body.attestations.data.toList.foldlM
      (processAttestation config checks · parentSlot ·) slashings = .ok attested) :
    -- The relation holds from `state` to `attested`.
    R state attested := by
  have proposed := foldlM_ok_rel R refl trans (fun _ _ _ ok => proposer ok) proposerOk
  have slashed := foldlM_ok_rel R refl trans (fun _ _ _ ok => attester ok) attesterOk
  have voted := foldlM_ok_rel R refl trans (fun _ _ _ ok => attestation ok) attestedOk
  exact trans proposed (trans slashed voted)

/-- The slashings and attestations keep one relation, and the operations after them another. -/
theorem processOperations_parts_of
    -- One relation for the slashings and attestations, another for the operations after them.
    (Prefix Suffix : BeaconState preset fork → BeaconState preset fork → Prop)
    -- The first relation is reflexive.
    (prefixRefl : ∀ s, Prefix s s)
    -- The first relation is transitive.
    (prefixTrans : ∀ {s t u}, Prefix s t → Prefix t u → Prefix s u)
    -- A successful proposer slashing keeps the first relation.
    (proposer : ∀ {s t} {slashing : ProposerSlashing},
      processProposerSlashing config checks s slashing = .ok t → Prefix s t)
    -- A successful attester slashing keeps the first relation.
    (attester : ∀ {s t} {slashing : AttesterSlashing preset fork},
      processAttesterSlashing config checks s slashing = .ok t → Prefix s t)
    -- A successful attestation keeps the first relation.
    (attestation : ∀ {s t} {parentSlot : Slot} {attestation : Attestation preset fork},
      processAttestation config checks s parentSlot attestation = .ok t → Prefix s t)
    -- The second relation is reflexive.
    (suffixRefl : ∀ s, Suffix s s)
    -- The second relation is transitive.
    (suffixTrans : ∀ {s t u}, Suffix s t → Suffix t u → Suffix s u)
    -- A successful deposit, before Heze, keeps the second relation.
    (deposit : ∀ {s t} {before : fork < .hegota} {deposit : Deposit},
      processDeposit config checks before s deposit = .ok t → Suffix s t)
    -- A successful voluntary exit keeps the second relation.
    (exit : ∀ {s t} {signed : SignedVoluntaryExit},
      processVoluntaryExit config checks s signed = .ok t → Suffix s t)
    -- A successful BLS-to-execution change keeps the second relation.
    (change : ∀ {s t} {signed : SignedBLSToExecutionChange},
      processBlsToExecutionChange config checks s signed = .ok t → Suffix s t)
    -- The execution requests, from Electra to Fulu, keep the second relation when they succeed.
    (requests : ∀ {s t} {body : BeaconBlockBody preset fork}
      {electra : .pectra ≤ fork ∧ fork < .glamsterdam},
      processExecutionRequests config s body electra = .ok t → Suffix s t)
    {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    -- The operations of a block body take `state` to `after`.
    (computed : processOperations config checks state body parentSlot = .ok after) :
    -- Some state `attested` is related to `state` by the first, and to `after` by the second.
    ∃ attested, Prefix state attested ∧ Suffix attested after := by
  obtain ⟨_, _, attested, proposersOk, attestersOk, attestationsOk, rest⟩ :=
    processOperations_folds_of Suffix suffixRefl suffixTrans deposit exit change requests computed
  exact ⟨attested, operations_first_folds_of Prefix prefixRefl prefixTrans proposer attester
    attestation proposersOk attestersOk attestationsOk, rest⟩

namespace BlockPreRequestLaws

variable {R : BeaconState preset fork → BeaconState preset fork → Prop}
  (laws : BlockPreRequestLaws config checks R)

include laws

/-- A BLS-to-execution change keeps a relation that its credential write keeps. -/
theorem blsChange {signed : SignedBLSToExecutionChange}
    (computed : processBlsToExecutionChange config checks state signed = .ok after) :
    R state after := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok computed
  exact laws.setValidatorAt
    (by simpa only [getValidator_eq_getValidatorAt] using run.validatorOk)
    (by simpa only [setValidator_eq_setValidatorAt] using run.nextOk) run.blsPrefix rfl

/-- The operations before the execution requests preserve the relation. -/
theorem preRequests {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    -- The fork is before Heze.
    {before : fork < .hegota}
    -- The states `proposers`, `slashings`, `attested`, `deposited` and `exited` after each fold.
    {proposers slashings attested deposited exited : BeaconState preset fork}
    -- The proposer slashings of the body take `state` to `proposers`.
    (proposerOk : body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) state = .ok proposers)
    -- The attester slashings take `proposers` to `slashings`.
    (attesterOk : body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposers = .ok slashings)
    -- The attestations take `slashings` to `attested`.
    (attestedOk : body.attestations.data.toList.foldlM
      (processAttestation config checks · parentSlot ·) slashings = .ok attested)
    -- The deposits take `attested` to `deposited`.
    (depositedOk : (body.deposits before).data.toList.foldlM
      (processDeposit config checks before) attested = .ok deposited)
    -- The voluntary exits take `deposited` to `exited`.
    (exitedOk : body.voluntaryExits.data.toList.foldlM
      (processVoluntaryExit config checks) deposited = .ok exited)
    -- The BLS-to-execution changes take `exited` to `after`.
    (changedOk : processBlsToExecutionChanges config checks exited body = .ok after) :
    -- The relation holds from `state` to `after`.
    R state after := by
  have voted := operations_first_folds_of R laws.refl
    (fun one two => laws.trans one two) (fun ok => laws.proposerSlashing ok)
    (fun ok => laws.attesterSlashing ok) (fun ok => laws.attestation ok)
    proposerOk attesterOk attestedOk
  have throughChanges := processOperations_depositsExitsChanges_of R laws.refl
    (fun one two => laws.trans one two) (fun ok => laws.deposit ok)
    (fun ok => laws.initiateValidatorExit (processVoluntaryExit_initiates ok))
    (fun ok => laws.blsChange ok) depositedOk exitedOk changedOk
  exact laws.trans voted throughChanges

end BlockPreRequestLaws

namespace BlockOperationLaws

variable {R : BeaconState preset fork → BeaconState preset fork → Prop}
  (laws : BlockOperationLaws config checks R)

include laws

/-- The operations of a successful block preserve the relation. -/
theorem processOperations {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    (computed : Consensus.processOperations config checks state body parentSlot = .ok after) :
    R state after := by
  obtain ⟨_, first, last⟩ :=
    processOperations_parts_of R R laws.refl (fun one two => laws.trans one two)
      (fun ok => laws.proposerSlashing ok) (fun ok => laws.attesterSlashing ok)
      (fun ok => laws.attestation ok) laws.refl (fun one two => laws.trans one two)
      (fun ok => laws.deposit ok) (fun ok => laws.initiateValidatorExit
        (processVoluntaryExit_initiates ok)) (fun ok => laws.toBlockPreRequestLaws.blsChange ok)
      (fun ok => laws.executionRequests ok) computed
  exact laws.trans first last

end BlockOperationLaws

/-- A successful block gives relations for its input, operations and sync stages. -/
theorem processBlock_parts_of
    -- Relations for the input stage, the operations and the sync stage.
    (Head Operations Tail : BeaconState preset fork → BeaconState preset fork → Prop)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    -- The steps that lead to the input of the operations keep the first relation.
    (input : ∀ {s t}, OperationsInput config checks engine s block t → Head s t)
    -- Successful operations of the block keep the second relation.
    (operations : ∀ {s t} {parentSlot : Slot},
      processOperations config checks s block.body parentSlot = .ok t → Operations s t)
    -- The third relation is reflexive.
    (tailRefl : ∀ s, Tail s s)
    -- A successful sync aggregate, from Altair, keeps the third relation.
    (sync : ∀ {s t} {altair : .altair ≤ fork} {aggregate : SyncAggregate preset},
      processSyncAggregate config checks s altair aggregate = .ok t → Tail s t)
    -- The block takes `state` to `after`.
    (computed : processBlock config checks engine state block = .ok after) :
    -- Some states `first` and `last` sit between the stages.
    ∃ first last,
      -- The input stage takes `state` to `first`.
      OperationsInput config checks engine state block first ∧
      -- The operations, with the slot of the latest header of `state`, take `first` to `last`.
      processOperations config checks first block.body state.latestBlockHeader.slot = .ok last ∧
      -- From Altair the sync aggregate takes `last` to `after`; before, `after` is `last`.
      (if altair : .altair ≤ fork then
        processSyncAggregate config checks last altair (block.body.syncAggregate altair)
      else pure last) = .ok after ∧
      -- The first relation holds from `state` to `first`.
      Head state first ∧
      -- The second relation holds from `first` to `last`.
      Operations first last ∧
      -- The third relation holds from `last` to `after`.
      Tail last after := by
  obtain ⟨run, rfl⟩ := processBlock_ok computed
  have started := OperationsInput.of_run run.input
  exact ⟨_, _, started, run.operatedOk, run.syncAggregate_ok, input started,
    operations run.operatedOk, run.syncedStep_of Tail tailRefl fun _ ok => sync ok⟩

/-- A successful block preserves a relation preserved at each stage. -/
theorem BlockOperationLaws.processBlock
    {R : BeaconState preset fork → BeaconState preset fork → Prop}
    -- Each block operation keeps the relation.
    (laws : BlockOperationLaws config checks R)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    -- The steps that lead to the input of the operations keep the relation.
    (input : ∀ {s t}, OperationsInput config checks engine s block t → R s t)
    -- A successful sync aggregate, from Altair, keeps the relation.
    (sync : ∀ {s t} {altair : .altair ≤ fork} {aggregate : SyncAggregate preset},
      processSyncAggregate config checks s altair aggregate = .ok t → R s t)
    -- The block takes `state` to `after`.
    (computed : processBlock config checks engine state block = .ok after) :
    -- The relation holds from `state` to `after`.
    R state after := by
  obtain ⟨_, _, -, -, -, first, middle, last⟩ :=
    processBlock_parts_of R R R input (fun ok => laws.processOperations ok)
      laws.refl sync computed
  exact laws.trans first (laws.trans middle last)

end EthLib.Consensus
