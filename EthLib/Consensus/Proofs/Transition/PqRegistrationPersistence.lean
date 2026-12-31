module

public import EthLib.Consensus.Proofs.Transition.PqRegistrationsLiveRun
public import EthLib.Consensus.Proofs.Transition.ValidatorKeysPq
import EthLib.Consensus.Proofs.Transition.BlockStep
import EthLib.Consensus.Proofs.Transition.EpochUpdates
import EthLib.Consensus.Proofs.Transition.PqRegistrationExits
import EthLib.Consensus.Proofs.Transition.WithdrawalCredentials

/-!
# The exact validator registration at the end of a Heze run

An exit removes the registration, and only an [authorized request][owner] can replace it.

[owner]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#replacing-instead-of-dropping-existing-registrations
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}
  {s t : BeaconState preset .hegota} {r : ValidatorPQRegistration}

/-- No request for this validator comes from its withdrawal address. -/
def Validator.NoOwnerPqRequest (v : Validator) (qs : Array ValidatorPQRegistrationRequest) : Prop :=
  ∀ q ∈ qs, q.validatorPubkey = v.pubkey →
    q.sourceAddress ≠ credentialAddress v.withdrawalCredentials

/-- The validator still holds the registration unless it has started to exit.

Until the PQ requests run, also track which requests could replace it. -/
private def Tracked (r : ValidatorPQRegistration) (s : BeaconState preset .hegota)
    (qs : Array ValidatorPQRegistrationRequest := #[]) : Prop :=
  ∃ v, s.validators.data[r.validatorIndex.toNat]? = some v ∧
    (v.exitEpoch = FAR_FUTURE_EPOCH →
      r ∈ (s.validatorPqRegistrations (by decide)).data ∧ v.NoOwnerPqRequest qs)

namespace Tracked

variable {qs : Array ValidatorPQRegistrationRequest}

private theorem same (held : Tracked r s qs)
    (validators : t.validators = s.validators := by rfl)
    (regs : t.validatorPqRegistrations = s.validatorPqRegistrations := by rfl) :
    Tracked r t qs := by
  unfold Tracked
  rw [validators, regs]
  exact held

private theorem set {i : Nat} {old new : Validator} (held : Tracked r s qs)
    (read : s.validators.data[i]? = some old)
    (write : s.setValidatorAt i new = .ok t)
    (exit : new.exitEpoch = old.exitEpoch)
    (auth : old.NoOwnerPqRequest qs → new.NoOwnerPqRequest qs := by
      simp [Validator.NoOwnerPqRequest]) :
    Tracked r t qs := by
  obtain ⟨v, found, keep⟩ := held
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok write
  simp only [Tracked, BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set]
  by_cases eq : i = r.validatorIndex.toNat
  · subst i
    have := Option.some.inj (found.symm.trans read)
    subst v
    exact ⟨new, Array.getElem?_set_self inside, fun far =>
      (keep (exit.symm.trans far)).imp_right auth⟩
  · exact ⟨v, by rw [Array.getElem?_set_ne inside eq]; exact found, keep⟩

/-- An exit or a queued consolidation removes only its source's registration. -/
private theorem remove {i : ValidatorIndex} (held : Tracked r s qs)
    (exited : ∃ v, t.validators.data[i.toNat]? = some v ∧ v.exitEpoch ≠ FAR_FUTURE_EPOCH)
    (others : i.toNat ≠ r.validatorIndex.toNat →
      t.validators.data[r.validatorIndex.toNat]? = s.validators.data[r.validatorIndex.toNat]?)
    (regs : t.validatorPqRegistrations = fun heze =>
      ⟨swapRemoveFirst (s.validatorPqRegistrations heze).data (·.validatorIndex == i)⟩) :
    Tracked r t qs := by
  by_cases eq : i = r.validatorIndex
  · subst i
    obtain ⟨v, read, started⟩ := exited
    exact ⟨v, read, fun far => absurd far started⟩
  obtain ⟨v, read, keep⟩ := held
  refine ⟨v, (others (fun e => eq (UInt64.toNat_inj.mp e))).trans read, fun far =>
    ⟨?_, (keep far).2⟩⟩
  -- Moving the last entry into the gap changes order but keeps every other owner.
  rw [regs]
  exact Array.mem_def.mpr ((swapRemoveFirst_perm _ _).mem_iff.mpr
    ((List.mem_eraseP_of_neg (by simpa using Ne.symm eq)).mpr (Array.mem_def.mp (keep far).1)))

private theorem exit {i : ValidatorIndex} (held : Tracked r s qs)
    (delay : config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY ≠ 0)
    (ok : initiateValidatorExit config s i = .ok t) : Tracked r t qs := by
  have exited := initiateValidatorExit_exiting delay ok
  obtain ⟨_, -, ⟨-, rfl⟩ | ⟨-, _, _, _, queue, -, write⟩⟩ := initiateValidatorExit_ok ok
  · exact held
  obtain ⟨_, _, rfl⟩ := exitEpochAndUpdateChurnAtFork_eq queue
  obtain ⟨inside, rfl⟩ := setValidator_ok write
  exact held.remove exited (fun other => Array.getElem?_set_ne inside other) rfl

private theorem consolidate {req : ConsolidationRequest} (held : Tracked r s qs)
    (delay : config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY ≠ 0)
    (ok : processConsolidationRequest config s (by decide) req = .ok t) : Tracked r t qs := by
  rcases consolidationRequest_cases ok with
    rfl | ⟨_, _, -, switched⟩ | ⟨_, _, _, _, -, queued⟩
  · exact held
  · -- A switch to compounding changes only the prefix of the credentials.
    obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps switched
    have write := run.switchedOk
    rw [setValidator_eq_setValidatorAt] at write
    have kept := held.set (getValidator_eq_ok_iff.mp run.validatorOk) write rfl
      (by simp [Validator.NoOwnerPqRequest, credentialAddress_set_zero])
    obtain ⟨_, result⟩ := queueExcessActiveBalance_writes run.queuedOk
    rw [SwitchToCompoundingValidatorRun.result, result]
    exact kept.same
  · refine held.remove (queueConsolidation_source_exiting delay queued) ?_
      (queueConsolidation_validatorPqRegistrations queued)
    obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
    obtain ⟨inside, written⟩ := setValidator_ok run.writtenOk
    rw [ConsolidationRun.result, written]
    exact fun other => Array.getElem?_set_ne inside other

private theorem withdraw {req : WithdrawalRequest} (held : Tracked r s qs)
    (delay : config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY ≠ 0)
    (ok : processWithdrawalRequest config s (by decide) req = .ok t) : Tracked r t qs := by
  rcases withdrawalRequest_cases ok with rfl | ⟨_, _, -, exited⟩ | ⟨_, _, _, -, partialOk⟩
  · exact held
  · exact held.exit delay exited
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure] at partialOk
  obtain ⟨_, _, _, _, partialOk⟩ := partialOk
  split at partialOk
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at partialOk
    obtain ⟨_, churn, _, _, _, _, rfl⟩ := partialOk
    obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churn
    exact held.same
  · cases partialOk
    exact held

private theorem request {q : ValidatorPQRegistrationRequest} (held : Tracked r s qs)
    (member : q ∈ qs)
    (ok : processValidatorPqRegistrationRequest s (by decide) q = .ok t) : Tracked r t qs := by
  obtain ⟨v, read, keep⟩ := held
  obtain ⟨_, rfl⟩ := processValidatorPqRegistrationRequest_eq ok
  refine ⟨v, read, fun far => ⟨?_, (keep far).2⟩⟩
  have old := (keep far).1
  rcases (processValidatorPqRegistrationRequest_provenance ok).2 r old with kept | named
  · exact kept
  -- A key match alone cannot replace the entry.
  --
  -- The write must pass the source check.
  rcases processValidatorPqRegistrationRequest_cases ok with
    unchanged | ⟨pos, _, _, found, -, -, -, source, -⟩
  · rw [unchanged]
    exact old
  rw [found, Option.map_some, Option.some.injEq] at named
  rw [← named, Array.getElem?_eq_getElem pos.isLt] at read
  have key := beq_iff_eq.mp (Array.findFinIdx?_eq_some_iff.mp found).1
  obtain rfl := Option.some.inj read
  exact absurd source.symm ((keep far).2 q member key.symm)

private theorem registrations {requests : ExecutionRequests preset .hegota}
    (held : Tracked r s (requests.validatorPqRegistrations (by decide)).data)
    (ok : processParentPqRegistrations s requests = .ok t) : Tracked r t := by
  unfold processParentPqRegistrations at ok
  rw [dite_eq_left (by decide)] at ok
  obtain ⟨middle, validators, builders⟩ := bind_ok_iff.mp ok
  rw [← Array.foldlM_toList] at validators builders
  have kept := foldlM_ok_invariant_of_mem
    (fun u => Tracked r u (requests.validatorPqRegistrations (by decide)).data)
    (fun _ _ _ mem prev step => prev.request (Array.mem_toList_iff.mp mem) step) held validators
  obtain ⟨v, found, keep⟩ := kept
  refine foldlM_ok_invariant (fun u => Tracked r u) (fun _ _ _ prev step => ?_)
    ⟨v, found, fun far => ⟨(keep far).1, by simp [Validator.NoOwnerPqRequest]⟩⟩ builders
  obtain ⟨_, rfl⟩ := processBuilderPqRegistrationRequest_eq step
  exact prev.same

private theorem parent {body : BeaconBlockBody preset .hegota} (held : Tracked r s)
    (delay : config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY ≠ 0)
    (quiet : ∀ v, s.validators.data[r.validatorIndex.toNat]? = some v →
      v.NoOwnerPqRequest ((body.parentExecutionRequests (by decide)).validatorPqRegistrations
        (by decide)).data)
    (ok : processParentExecutionPayload config checks s (by decide) body = .ok t) :
    Tracked r t := by
  rcases processParentExecutionPayload_ok ok with ⟨-, -, rfl⟩ |
    ⟨-, settled, _, _, _, _, _, _, _, _, _, payment, deposits, withdrawals, consolidations,
      builders, exits, regs, voluntary, -, rfl⟩
  · exact held
  -- The earlier requests may remove other registrations or switch the credential prefix.
  let pending := fun u : BeaconState preset .hegota => Tracked r u
    ((body.parentExecutionRequests (by decide)).validatorPqRegistrations (by decide)).data
  have start : pending settled := by
    rw [settleParentPayment_eq payment]
    obtain ⟨v, read, keep⟩ := held
    exact ⟨v, read, fun far => ⟨(keep far).1, quiet v read⟩⟩
  have deposited := foldlM_ok_invariant pending (fun _ _ _ prev step => by
    obtain ⟨-, -, -, _, _, rfl⟩ := processDepositRequest_ok step
    exact prev.same) start deposits
  have withdrawn := foldlM_ok_invariant pending
    (fun _ _ _ prev step => prev.withdraw delay step) deposited withdrawals
  have consolidated := foldlM_ok_invariant pending
    (fun _ _ _ prev step => prev.consolidate delay step) withdrawn consolidations
  have added := foldlM_ok_invariant pending (fun _ _ _ prev step => by
    obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders step
    exact prev.same) consolidated builders
  have exited := foldlM_ok_invariant pending (fun _ _ _ prev step => by
    obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders step
    exact prev.same) added exits
  rw [processParentVoluntaryExits_of_lt_pq (by decide)] at voluntary
  cases voluntary
  exact (exited.registrations regs).same

/-! ## The rest of the block -/

private def Keeps (r : ValidatorPQRegistration) (s t : BeaconState preset .hegota) : Prop :=
  Tracked r s → Tracked r t

private theorem trans {u : BeaconState preset .hegota}
    (one : Keeps r s t) (two : Keeps r t u) : Keeps r s u :=
  fun held => two (one held)

private theorem increase {i : ValidatorIndex} {amount : Gwei}
    (ok : increaseBalance s i amount = .ok t) : Keeps r s t := by
  obtain ⟨_, write⟩ := increaseBalance_ok ok
  obtain ⟨_, rfl⟩ := setBalance_ok write
  exact fun held => held.same

private theorem decrease {i : ValidatorIndex} {amount : Gwei}
    (ok : decreaseBalance s i amount = .ok t) : Keeps r s t := by
  obtain ⟨_, write⟩ := decreaseBalance_ok ok
  obtain ⟨_, rfl⟩ := setBalance_ok write
  exact fun held => held.same

private theorem slash {i : ValidatorIndex} {w : Option ValidatorIndex}
    (delay : config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY ≠ 0)
    (ok : slashValidator config s i w = .ok t) : Keeps r s t := by
  intro held
  obtain ⟨run, rfl⟩ := slashValidator_ok ok
  have exited := held.exit delay run.exitedOk
  have write := run.markedOk
  rw [setValidator_eq_setValidatorAt] at write
  have marked := exited.set (getValidator_eq_ok_iff.mp run.validatorOk) write rfl
  have paid := trans (decrease run.loweredOk)
    (trans (increase run.raisedOk) (increase run.whistleblowerPaidOk)) marked.same
  rw [run.result_writes]
  exact paid.same

private theorem operations (delay : config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY ≠ 0) :
    BlockOperationLaws config checks (Keeps (preset := preset) r) where
  refl _ := id
  trans := trans
  proposerSlashing ok := slash delay (slashValidator_of_processProposerSlashing ok)
  attesterSlashing ok :=
    foldlM_slashIfSlashable_rel (Keeps r) (fun _ => id) trans
      (fun _ _ slashed => slash delay slashed)
      (foldlM_slashIfSlashable_of_processAttesterSlashing ok)
  attestation ok held := by
    rw [processAttestation_of_altair (by decide)] at ok
    obtain ⟨run, rfl⟩ := processAttestationAltair_steps ok
    have raised := increase run.raisedOk (r := r) (by
      unfold setEpochParticipation
      split <;> exact held.same)
    rw [run.result_writes]
    exact raised.same
  deposit := @fun _ _ before => absurd before (by decide)
  initiateValidatorExit ok held := held.exit delay ok
  setValidatorAt read write _ shape held := by
    subst shape
    exact held.set (getValidatorAt_eq_ok_iff.mp read) write rfl
  executionRequests := @fun _ _ _ electra => absurd electra (by decide)

private theorem sync {aggregate : SyncAggregate preset}
    (ok : processSyncAggregate config checks s (by decide) aggregate = .ok t) : Keeps r s t := by
  obtain ⟨run, rfl⟩ := processSyncAggregate_ok ok
  have folded := run.nextOk
  rw [← Array.foldlM_toList] at folded
  refine foldlM_ok_rel (Keeps r) (fun _ => id) trans (fun _ member _ step => ?_) folded
  cases signed : member.2
  · exact decrease ((applySyncReward_ok_iff_of_unsigned signed).mp step)
  · obtain ⟨reward, rfl⟩ := applySyncReward_ok_of_signed signed step
    exact trans (increase reward.raisedOk) (increase reward.paidOk)

private theorem block {engine : ExecutionEngine preset .hegota}
    {b : BeaconBlock preset .hegota} (held : Tracked r s)
    (delay : config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY ≠ 0)
    (quiet : ∀ v, s.validators.data[r.validatorIndex.toNat]? = some v →
      v.NoOwnerPqRequest ((b.body.parentExecutionRequests (by decide)).validatorPqRegistrations
        (by decide)).data)
    (ok : processBlock config checks engine s b = .ok t) : Tracked r t := by
  obtain ⟨run, rfl⟩ := processBlock_ok ok
  let start := run.input
  have paid := held.parent delay quiet (start.parentedOk (by decide))
  have headed : Tracked r start.headed := by
    obtain ⟨_, _, eq⟩ := processBlockHeader_eq start.headedOk
    rw [eq]
    exact paid.same
  have executed := processBlockExecution_of_writes (Keeps r) id trans
    (fun ok => processWithdrawals_of (Keeps r) id (fun _ applied =>
      applyExpectedWithdrawals_of_setters (Keeps r) (fun _ => id) trans
        (fun step prev => by rw [applyWithdrawal_eq step]; exact prev.same)
        (fun _ _ prev => prev.same) (fun _ _ prev => prev.same)
        (fun _ _ prev => prev.same) (fun _ _ prev => prev.same)
        (fun _ _ prev => prev.same) (fun _ _ prev => prev.same) applied) ok)
    (fun _ _ prev => prev.same) (start.executedOk (by decide)) headed
  have input : Tracked r start.result := by
    obtain ⟨_, eq⟩ := processRandao_eq start.revealedOk
    rw [StateBeforeOperationsRun.result, start.votedSkipped (by decide), eq]
    exact executed.same
  exact run.syncedStep_of (Keeps r) (fun _ => id) (fun _ ok => sync ok)
    ((operations delay).processOperations run.operatedOk input)

/-! ## Slot advances -/

private theorem registry (delay : config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY ≠ 0)
    (ok : processRegistryUpdates config s = .ok t) : Keeps r s t := by
  intro held
  refine processRegistryUpdates_invariant_of_electra (by decide) (fun u => Tracked r u)
    (fun _ _ _ _ _ prev step => ?_) held ok
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at step
  obtain ⟨_, found, step⟩ := step
  have read := getValidatorAt_eq_ok_iff.mp found
  split at step
  · simp only [bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨_, _, write⟩ := step
    exact prev.set read write rfl
  split at step
  · -- A low balance can start an exit even in a slot without a block.
    simp only [bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨_, _, exited⟩ := step
    exact prev.exit delay exited
  split at step
  · exact prev.set read (liftAccessor_ok.mp step) rfl
  · cases step
    exact prev

private theorem deposit {d : PendingDeposit}
    (ok : applyPendingDeposit config checks s d = .ok t) : Keeps r s t := by
  intro held
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, raised⟩ | ⟨-, added⟩
  · exact held
  · exact increase raised held
  -- A new validator comes after every existing owner.
  have pushed := addValidatorToRegistry_validators_eq_push added
  obtain ⟨_, rfl⟩ := addValidatorToRegistry_ok added
  obtain ⟨v, found, keep⟩ := held
  obtain ⟨inside, rfl⟩ := Array.getElem?_eq_some_iff.mp found
  exact ⟨_, by rw [pushed, Array.getElem?_push_lt inside], keep⟩

private theorem edge {stage : EpochStage} (delay : config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY ≠ 0)
    (ok : EpochStage.Edge config checks stage s t) : Keeps r s t := by
  cases stage
  case registry => exact registry delay ok
  case pendingDeposits =>
    simp only [EpochStage.Edge, show Fork.pectra ≤ .hegota by decide, ↓reduceDIte] at ok
    exact processPendingDeposits_of (Keeps r) (fun _ => id) trans
      (fun step => deposit step) (fun _ _ _ held => held.same) ok
  case effectiveBalances =>
    intro held
    refine processEffectiveBalanceUpdates_induction (fun u => Tracked r u)
      (fun _ _ _ prev step => ?_) held ok
    simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨_, found, _, _, _, _, write⟩ := step
    exact prev.set (getValidatorAt_eq_ok_iff.mp found) write rfl
  all_goals
    obtain ⟨vs, -, regs, -⟩ := ok.registration_fields ⟨nofun, nofun, nofun⟩
    exact fun held => held.same vs regs

private theorem advance (held : Tracked r s)
    (delay : config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY ≠ 0)
    (ok : advanceSlot config checks s = .ok t) : Tracked r t := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have cached : Tracked r run.cached := by rw [cachedEq]; exact held.same
  have epoched : Tracked r run.epoched := by
    obtain ⟨_, epoch⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases run.epochedOk
    · exact (processEpoch_trace epoch).transport (Keeps r) (fun _ => id) trans
        (fun _ _ _ _ step => edge delay (EpochStage.action_cases.mp step)) cached
    · exact same ▸ cached
  exact epoched.same

end Tracked

/-! ## Runs and the input to migration -/

/-- No Heze block pairs this validator's key with its withdrawal address in a PQ request.

The check uses the registry before each block and the parent requests in that block. -/
def Run.NoOwnerPqRequest {first last : ForkedBeaconState preset}
    (run : Run config checks first last) (index : ValidatorIndex) : Prop :=
  ∀ {before after : BeaconState preset .hegota} {engine : ExecutionEngine preset .hegota}
    {signed : SignedBeaconBlock preset .hegota}
    {due : upgradeDue config { fork := .hegota, state := before } = false}
    {ok : applySignedBlock config checks engine before signed true = .ok after},
    run.Contains (.block engine signed due ok) →
    ∀ v, before.validators.data[index.toNat]? = some v →
      v.NoOwnerPqRequest
        ((signed.message.body.parentExecutionRequests (by decide)).validatorPqRegistrations
          (by decide)).data

private theorem Tracked.run {last : ForkedBeaconState preset}
    -- The validator either holds the record or has started to exit.
    (held : Tracked r s)
    -- A run starts at this Heze state.
    (steps : Run config checks { fork := .hegota, state := s } last)
    -- Each new exit sets an epoch below the far future.
    (delay : config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY ≠ 0)
    -- No block carries a PQ request from the owner.
    (quiet : steps.NoOwnerPqRequest r.validatorIndex) :
    -- If the run ends at Heze, the registration still holds unless the owner has started to exit.
    ∀ t, last = { fork := .hegota, state := t } → Tracked r t := by
  induction steps with
  | nil =>
    intro t eq
    cases eq
    exact held
  | snoc pre step ih =>
    have earlier := ih (fun member => quiet (.earlier member step))
    intro t eq
    cases step with
    | slot ok =>
      subst eq
      obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
      -- A run that starts and ends at Heze cannot have crossed into PQ.
      have le := fork_le_of_chainSteps pre.chainSteps
      have unchanged := processUpgrades_eq_of_fork_le upgrades le
      rename_i middle
      obtain ⟨fork, state⟩ := middle
      cases unchanged
      exact (earlier _ rfl).advance delay slotOk
    | block engine signed due ok =>
      cases eq
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      exact (earlier _ rfl).block delay (quiet (.last pre _)) blockRun.processedOk

variable {g : ForkedBeaconState preset}

private theorem Tracked.start
    (slots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (genesis : Genesis config checks g)
    -- The first run ends at a Heze state.
    (prefixRun : Run config checks g { fork := .hegota, state := s })
    (member : r ∈ (s.validatorPqRegistrations (by decide)).data) : Tracked r s := by
  obtain ⟨v, found, -⟩ := (reachable_pqRegistrationsLive slots genesis prefixRun).validators
    (by dsimp only; decide) r member
  exact ⟨v, found, fun _ => ⟨member, by simp [Validator.NoOwnerPqRequest]⟩⟩

/-- An unexited validator keeps its exact registration along a Heze run without an owner request. -/
theorem Run.mem_validatorPqRegistrations
    -- At least two slots per epoch give the owner invariant from genesis.
    (slots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- A positive withdrawability delay keeps each new exit below the far future.
    (delay : config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY ≠ 0)
    -- The initial state of the chain comes from genesis deposits.
    (genesis : Genesis config checks g)
    -- The first run ends at a Heze state.
    (prefixRun : Run config checks g { fork := .hegota, state := s })
    -- The state holds this registration.
    (member : r ∈ (s.validatorPqRegistrations (by decide)).data)
    -- The next blocks and slots end at Heze.
    (steps : Run config checks { fork := .hegota, state := s } { fork := .hegota, state := t })
    -- No block carries a request for this validator from its withdrawal address.
    (quiet : steps.NoOwnerPqRequest r.validatorIndex)
    -- The final registry has this validator at the registered index.
    {v : Validator} (found : t.validators.data[r.validatorIndex.toNat]? = some v)
    -- The validator has not started to exit.
    (open_ : v.exitEpoch = FAR_FUTURE_EPOCH) :
    -- The whole record remains, including its sweep threshold and slot of registration.
    r ∈ (t.validatorPqRegistrations (by decide)).data := by
  have start := Tracked.start slots genesis prefixRun member
  obtain ⟨_, read, keep⟩ := start.run steps delay quiet t rfl
  obtain rfl := Option.some.inj (read.symm.trans found)
  exact (keep open_).1

/-- A self-registration survives to the upgrade unless its owner exits or sends a new request. -/
theorem Run.validatorPqRegistration_at_upgrade
    -- At least two slots per epoch give the owner invariant from genesis.
    (slots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- A positive withdrawability delay keeps each new exit below the far future.
    (delay : config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY ≠ 0)
    -- The initial state of the chain comes from genesis deposits.
    (genesis : Genesis config checks g)
    -- The first run ends at a Heze state.
    (prefixRun : Run config checks g { fork := .hegota, state := s })
    -- The state holds this registration.
    (member : r ∈ (s.validatorPqRegistrations (by decide)).data)
    -- The validator registered for itself.
    (self : r.targetIndex = r.validatorIndex)
    -- The second run continues from that state.
    {last : ForkedBeaconState preset}
    (steps : Run config checks { fork := .hegota, state := s } last)
    -- No Heze block carries a PQ request for this validator from its withdrawal address.
    (quiet : steps.NoOwnerPqRequest r.validatorIndex)
    -- This slot crosses from Heze to PQ.
    {post : BeaconState preset .pq}
    {cross : advanceSlotAcross config checks { fork := .hegota, state := t } =
      .ok { fork := .pq, state := post }}
    -- This slot step belongs to the second run.
    (crossing : steps.Contains (.slot cross)) :
    -- The slot advance gives the Heze state that the upgrade reads.
    ∃ (pre : BeaconState preset .hegota) (v : Validator),
      advanceSlot config checks t = .ok pre ∧
      -- The upgrade gives the PQ state at the end of the slot step.
      upgradeToPq config pre = .ok post ∧
      -- The validator is still at its index.
      pre.validators.data[r.validatorIndex.toNat]? = some v ∧
      -- If it has not started to exit, its exact registration remains.
      (v.exitEpoch = FAR_FUTURE_EPOCH →
        r ∈ (pre.validatorPqRegistrations (by decide)).data ∧
        -- The upgrade selects its data if its key is no validator's legacy key.
        ((∀ other ∈ pre.validators.data,
          (computeLegacyXmssPubkey other.pubkey.bytes).bytes ≠ pqKey r.pqData) →
          (validatorPqData pre)[r.validatorIndex]? = some r.pqData)) := by
  obtain ⟨before, rest, rfl⟩ := steps.contains_split _ crossing
  have earlier : before.NoOwnerPqRequest r.validatorIndex :=
    fun mem => quiet ((Run.contains_append _ _ _).mpr (.inl (.earlier mem _)))
  -- The final slot may still process an epoch before the upgrade.
  obtain ⟨pre, advanced, upgrades⟩ := bind_ok_iff.mp cross
  have start := Tracked.start slots genesis prefixRun member
  obtain ⟨v, found, keep⟩ := (start.run before delay earlier t rfl).advance delay advanced
  refine ⟨pre, v, advanced, ?_, found, fun far => ⟨(keep far).1, ?_⟩⟩
  · rw [processUpgrades] at upgrades
    split at upgrades
    · obtain ⟨next, nextOk, restOk⟩ := bind_ok_iff.mp upgrades
      obtain ⟨after, upgraded, eq⟩ := bind_ok_iff.mp nextOk
      cases eq
      cases processUpgrades_eq_of_pq_le restOk (Nat.le_refl _)
      exact upgraded
    · cases upgrades
  · have distinct := advanceSlot_pqRegistrationsDistinct advanced (by dsimp only; decide)
      ((prefixRun.append before).pqRegistrationsDistinct genesis _)
    exact validatorPqData_getElem?_of_mem distinct.2.1 (keep far).1 self

end EthLib.Consensus
