module

public import EthLib.Consensus.Proofs.Transition.EffectiveKept
public import EthLib.Consensus.Proofs.Transition.WithdrawalRun
import EthLib.Consensus.Proofs.Credentials
import EthLib.Consensus.Proofs.DirectSafety.ChurnBounds
import EthLib.Consensus.Proofs.Transition.BlockLedger
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.RegistryWrites
import EthLib.Consensus.Proofs.Transition.ValidatorStep
import EthLib.Consensus.Proofs.Transition.WithdrawalCredentials

/-!
# Proofs: an exited validator loses balance only to its own withdrawals

Once its sync committee seats and its withdrawal delay end, an exited validator keeps its balance.

It loses only the withdrawals that the run charges to it, each paid to its credentials' address.
-/

public section

namespace EthLib.Consensus

open Base Internal

variable {p : Preset} {c : Config} {K : SignatureChecks} {f : Fork} {s t u : BeaconState p f}

/-! ## A retired validator inside a slot -/

/-- An unslashed validator whose exit is past and whose balance is withdrawable at the epoch `E`. -/
private structure Retired (E : Epoch) (v : Validator) : Prop where
  unslashed : v.slashed = false
  exited : v.exitEpoch < E
  withdrawable : v.withdrawableEpoch ≤ E

/-- A retired validator has an exit epoch. -/
private theorem Retired.exitSet {E : Epoch} {v : Validator} (retired : Retired E v) :
    v.exitEpoch ≠ FAR_FUTURE_EPOCH := by
  intro far
  have before := UInt64.lt_iff_toNat_lt.mp retired.exited
  have bound := E.toNat_lt
  have value : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  rw [far] at before
  omega

/-- No pending consolidation takes the balance of the validator `i`. -/
private def NotConsolidating (i : ValidatorIndex) (s : BeaconState p f) : Prop :=
  ∀ electra : .pectra ≤ f, ∀ pending ∈ (s.pendingConsolidations electra).data.toList,
    pending.sourceIndex ≠ i

/-- What stays of a retired validator: its exit, and its credentials once they name an address. -/
private structure RecordKept (v w : Validator) : Prop where
  unslashed : w.slashed = false
  exitEpoch : w.exitEpoch = v.exitEpoch
  withdrawableEpoch : w.withdrawableEpoch = v.withdrawableEpoch
  credentials : hasExecutionWithdrawalCredential v = true →
    w.withdrawalCredentials = v.withdrawalCredentials

/-- A step inside a slot that keeps a retired validator `i` and lowers no balance of it. -/
private structure RetiredStep (i : ValidatorIndex) (s t : BeaconState p f) : Prop where
  slot : t.slot = s.slot
  kept : ∀ v, s.validators.data[i.toNat]? = some v → Retired (getCurrentEpoch s) v →
    NotConsolidating i s →
      (∃ w, t.validators.data[i.toNat]? = some w ∧ RecordKept v w) ∧ NotConsolidating i t ∧
        actualBalanceAt ⟨f, s⟩ i.toNat ≤ actualBalanceAt ⟨f, t⟩ i.toNat

/-- A step that keeps the exact record of a retired validator `i` and lowers no balance of it. -/
private structure RecordStep (i : ValidatorIndex) (s t : BeaconState p f) : Prop where
  slot : t.slot = s.slot
  kept : ∀ v, s.validators.data[i.toNat]? = some v → Retired (getCurrentEpoch s) v →
    t.validators.data[i.toNat]? = some v ∧
      actualBalanceAt ⟨f, s⟩ i.toNat ≤ actualBalanceAt ⟨f, t⟩ i.toNat

private theorem RecordKept.refl {v : Validator} (unslashed : v.slashed = false) :
    RecordKept v v :=
  ⟨unslashed, rfl, rfl, fun _ => rfl⟩

/-- An execution address of the first record carries to the second, with each payment to it. -/
private theorem RecordKept.transfer {v w : Validator} (kept : RecordKept v w)
    {address : ExecutionAddress}
    (paid : hasExecutionWithdrawalCredential v = true ∧
      address = credentialAddress v.withdrawalCredentials) :
    hasExecutionWithdrawalCredential w = true ∧
      address = credentialAddress w.withdrawalCredentials := by
  have same := kept.credentials paid.1
  exact ⟨(hasExecutionWithdrawalCredential_congr same).trans paid.1, by rw [same]; exact paid.2⟩

private theorem RecordKept.trans {v w z : Validator} (one : RecordKept v w)
    (two : RecordKept w z) : RecordKept v z where
  unslashed := two.unslashed
  exitEpoch := two.exitEpoch.trans one.exitEpoch
  withdrawableEpoch := two.withdrawableEpoch.trans one.withdrawableEpoch
  credentials executes := by
    have same := one.credentials executes
    rw [two.credentials ((hasExecutionWithdrawalCredential_congr same).trans executes), same]

private theorem RecordKept.retired {E E' : Epoch} {v w : Validator} (kept : RecordKept v w)
    (retired : Retired E v) (later : E ≤ E') : Retired E' w :=
  ⟨kept.unslashed, kept.exitEpoch ▸ UInt64.lt_of_lt_of_le retired.exited later,
    kept.withdrawableEpoch ▸ UInt64.le_trans retired.withdrawable later⟩

private theorem RetiredStep.refl {i : ValidatorIndex} (s : BeaconState p f) : RetiredStep i s s :=
  ⟨rfl, fun v read retired queue => ⟨⟨v, read, .refl retired.unslashed⟩, queue, Nat.le_refl _⟩⟩

private theorem RetiredStep.trans {i : ValidatorIndex} (one : RetiredStep i s t)
    (two : RetiredStep i t u) : RetiredStep i s u where
  slot := two.slot.trans one.slot
  kept v read retired queue := by
    obtain ⟨⟨w, readW, keptW⟩, queueW, low⟩ := one.kept v read retired queue
    have later : getCurrentEpoch s ≤ getCurrentEpoch t := by
      simp only [getCurrentEpoch, one.slot]
      exact UInt64.le_refl _
    obtain ⟨⟨z, readZ, keptZ⟩, queueZ, low'⟩ :=
      two.kept w readW (keptW.retired retired later) queueW
    exact ⟨⟨z, readZ, keptW.trans keptZ⟩, queueZ, Nat.le_trans low low'⟩

private theorem RecordStep.refl {i : ValidatorIndex} (s : BeaconState p f) : RecordStep i s s :=
  ⟨rfl, fun _ read _ => ⟨read, Nat.le_refl _⟩⟩

private theorem RecordStep.trans {i : ValidatorIndex} (one : RecordStep i s t)
    (two : RecordStep i t u) : RecordStep i s u where
  slot := two.slot.trans one.slot
  kept v read retired := by
    obtain ⟨readT, low⟩ := one.kept v read retired
    have epoch : getCurrentEpoch t = getCurrentEpoch s := by simp only [getCurrentEpoch, one.slot]
    obtain ⟨readU, low'⟩ := two.kept v readT (epoch ▸ retired)
    exact ⟨readU, Nat.le_trans low low'⟩

private theorem RecordStep.retiredStep {i : ValidatorIndex} (step : RecordStep i s t)
    (queue : NotConsolidating i s → NotConsolidating i t) : RetiredStep i s t :=
  ⟨step.slot, fun v read retired notConsolidating =>
    have ⟨readT, low⟩ := step.kept v read retired
    ⟨⟨v, readT, .refl retired.unslashed⟩, queue notConsolidating, low⟩⟩

private theorem NotConsolidating.of_eq {i : ValidatorIndex} (same : SamePendingQueue s t)
    (queue : NotConsolidating i s) : NotConsolidating i t := by
  unfold SamePendingQueue at same
  unfold NotConsolidating
  rw [same]
  exact queue

private theorem slot_of_writes (step : WritesRegistry s t) : t.slot = s.slot :=
  step.keeps (R := fun s t => t.slot = s.slot) fun _ _ => rfl

private theorem actualBalanceAt_of_balances {i : ℕ} (same : t.balances = s.balances) :
    actualBalanceAt ⟨f, t⟩ i = actualBalanceAt ⟨f, s⟩ i := by
  simp only [actualBalanceAt, same]

/-- Replacing another validator keeps the record at `i`. -/
private theorem read_setValidator {i j : ValidatorIndex} {v w : Validator}
    (set : s.setValidator j w = .ok t) (other : i ≠ j)
    (read : s.validators.data[i.toNat]? = some v) : t.validators.data[i.toNat]? = some v :=
  getValidator_eq_ok_iff.mp
    ((getValidator_setValidator_of_ne set other).trans (getValidator_eq_ok_iff.mpr read))

private theorem balances_setValidator {j : ValidatorIndex} {v : Validator}
    (set : s.setValidator j v = .ok t) : t.balances = s.balances := by
  obtain ⟨_, rfl⟩ := setValidator_ok set
  rfl

/-- Starting an exit keeps the record of a validator that already has an exit. -/
private theorem read_initiateValidatorExit {i j : ValidatorIndex} {v : Validator}
    (read : s.validators.data[i.toNat]? = some v) (exitSet : v.exitEpoch ≠ FAR_FUTURE_EPOCH)
    (ok : initiateValidatorExit c s j = .ok t) : t.validators.data[i.toNat]? = some v := by
  obtain ⟨w, found, ⟨_, rfl⟩ | ⟨unset, queued, _, _, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok ok
  · exact read
  · have other : i ≠ j := by
      rintro rfl
      exact exitSet (Option.some.inj (read.symm.trans (getValidator_eq_ok_iff.mp found)) ▸ unset)
    rw [← (exitQueue_validators_removed queue).1] at read
    exact read_setValidator set other read

/-- Slashing a slashable validator leaves a retired one alone. -/
private theorem recordStep_slashValidator {i j : ValidatorIndex} {w : Validator}
    (found : getValidator s j = .ok w)
    (slashable : isSlashableValidator w (getCurrentEpoch s) = true)
    (ok : slashValidator c s j = .ok t) : RecordStep i s t := by
  refine ⟨slot_of_writes (writesRegistry_slashValidator ok), fun v read retired => ?_⟩
  -- A withdrawable validator is not slashable, so it is not the slashed one.
  have other : i ≠ j := by
    rintro rfl
    cases Option.some.inj (read.symm.trans (getValidator_eq_ok_iff.mp found))
    simp only [isSlashableValidator, Bool.and_eq_true, decide_eq_true_eq] at slashable
    exact UInt64.lt_irrefl _ (UInt64.lt_of_lt_of_le slashable.2 retired.withdrawable)
  refine ⟨getValidator_eq_ok_iff.mp ((getValidator_slashValidator_of_ne ok other).trans
    (getValidator_eq_ok_iff.mpr read)), ?_⟩
  cases held : s.balances.data[i.toNat]? with
  | none => simp [actualBalanceAt, held]
  | some balance =>
    obtain ⟨_, _, -, -, balances⟩ := balance_slashValidator found ok
    obtain ⟨paid, readPaid, value⟩ := balances _ balance held
    have apart : j.toNat ≠ i.toNat := fun same => other (UInt64.toNat_inj.mp same).symm
    simp only [actualBalanceAt, held, readPaid, Option.map_some, Option.getD_some, value, apart,
      ↓reduceIte]
    omega

private theorem retiredStep_foldlM {i : ValidatorIndex} {α ε : Type}
    {step : BeaconState p f → α → Except ε (BeaconState p f)} {items : List α}
    (each : ∀ a x b, step a x = .ok b → RetiredStep i a b) (ok : items.foldlM step s = .ok t) :
    RetiredStep i s t :=
  foldlM_ok_rel (RetiredStep i) .refl .trans each ok

private theorem retiredStep_proposerSlashing {i : ValidatorIndex} {x : ProposerSlashing f}
    (ok : processProposerSlashing c K s x = .ok t) : RetiredStep i s t := by
  have ⟨run, _⟩ := processProposerSlashing_steps ok
  exact (recordStep_slashValidator run.proposerOk run.slashable
    (slashValidator_of_processProposerSlashing ok)).retiredStep (.of_eq (.proposer ok))

private theorem retiredStep_attesterSlashing {i : ValidatorIndex} {x : AttesterSlashing p f}
    (ok : processAttesterSlashing c K s x = .ok t) : RetiredStep i s t :=
  (foldlM_slashIfSlashable_rel (RecordStep i) .refl .trans
    (fun found slashable slashed => recordStep_slashValidator found slashable slashed)
    (foldlM_slashIfSlashable_of_processAttesterSlashing ok)).retiredStep (.of_eq (.attester ok))

private theorem recordStep_initiateValidatorExit {i j : ValidatorIndex}
    (ok : initiateValidatorExit c s j = .ok t) : RecordStep i s t :=
  ⟨slot_of_writes (writesRegistry_initiateValidatorExit ok), fun _ read retired =>
    ⟨read_initiateValidatorExit read retired.exitSet ok,
      Nat.le_of_eq (actualBalanceAt_of_balances (balances_initiateValidatorExit ok)).symm⟩⟩

private theorem recordStep_of_eq {i : ValidatorIndex} (slot : t.slot = s.slot)
    (validators : t.validators = s.validators) (balances : t.balances = s.balances) :
    RecordStep i s t :=
  ⟨slot, fun _ read _ => ⟨by rw [validators]; exact read,
    Nat.le_of_eq (actualBalanceAt_of_balances balances).symm⟩⟩

/-- A step that writes none of the fields that matter here. -/
private theorem retiredStep_of_eq {i : ValidatorIndex} (slot : t.slot = s.slot)
    (validators : t.validators = s.validators) (balances : t.balances = s.balances)
    (queue : t.pendingConsolidations = s.pendingConsolidations) : RetiredStep i s t :=
  (recordStep_of_eq slot validators balances).retiredStep (.of_eq queue)

/-- An attestation writes flags and pays the proposer. -/
private theorem retiredStep_attestation {i : ValidatorIndex} (electra : .pectra ≤ f) {n : Slot}
    {x : Attestation p f} (ok : processAttestation c K s n x = .ok t) : RetiredStep i s t := by
  refine RecordStep.retiredStep ?_ (.of_eq (.attestation electra ok))
  rw [processAttestation_of_altair (Nat.le_trans (by decide) electra)] at ok
  obtain ⟨run, rfl⟩ := processAttestationAltair_steps ok
  rw [run.result_writes]
  have paid := run.raisedOk
  rw [setEpochParticipation_eq] at paid
  have slot := slot_of_writes (writesRegistry_increaseBalance paid)
  refine ⟨slot, fun v read _ => ⟨?_, ?_⟩⟩
  · exact (congrArg (·.data[i.toNat]?) (increaseBalance_validators paid)).trans read
  · exact Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_of_eq (actualBalanceAt_increaseBalance paid i.toNat).symm)

/-- From Electra a deposit is queued, and at most adds a record at the end. -/
private theorem retiredStep_deposit {i : ValidatorIndex} (electra : .pectra ≤ f)
    {early : f < .hegota} {x : Deposit} (ok : processDeposit c K early s x = .ok t) :
    RetiredStep i s t := by
  refine RecordStep.retiredStep ⟨slot_of_writes (writesRegistry_processDeposit ok),
    fun v read _ => ?_⟩ (.of_eq (.deposit electra ok))
  obtain ⟨-, -, n, -, applied⟩ := processDeposit_ok ok
  rcases applyDeposit_cases applied with rfl | ⟨_, m, _, rfl | ⟨-, added⟩, -, rfl⟩ | ⟨no, -⟩
  · exact ⟨read, Nat.le_refl _⟩
  · exact ⟨read, Nat.le_refl _⟩
  · have inside : i.toNat < s.validators.data.size := (Array.getElem?_eq_some_iff.mp read).1
    obtain ⟨-, balance, -⟩ := addValidatorToRegistry_kept (Nat.le_trans (by decide) electra)
      added (index := i.toNat) inside
    refine ⟨?_, Nat.le_of_eq ?_⟩
    · simpa [addValidatorToRegistry_validators_eq_push added, Array.getElem?_push,
        Nat.ne_of_lt inside] using read
    · simp only [actualBalanceAt, balance]
  · exact absurd electra (Nat.not_le_of_lt no)

private theorem retiredStep_voluntaryExit {i : ValidatorIndex} {x : SignedVoluntaryExit}
    (ok : processVoluntaryExit c K s x = .ok t) : RetiredStep i s t :=
  (recordStep_initiateValidatorExit (processVoluntaryExit_initiates ok)).retiredStep
    (.of_eq (.voluntary ok))

/-- A change of BLS credentials gives an address to a validator that has none. -/
private theorem retiredStep_blsChange {i : ValidatorIndex} {x : SignedBLSToExecutionChange}
    (ok : processBlsToExecutionChange c K s x = .ok t) : RetiredStep i s t := by
  have queue : SamePendingQueue s t := .bls ok
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
  refine ⟨slot_of_writes (writesRegistry_setValidator run.nextOk), fun v read retired held =>
    ⟨?_, .of_eq queue held,
      Nat.le_of_eq (actualBalanceAt_of_balances (balances_setValidator run.nextOk)).symm⟩⟩
  by_cases changed : i = x.message.validatorIndex
  · subst changed
    cases Option.some.inj (read.symm.trans (getValidator_eq_ok_iff.mp run.validatorOk))
    refine ⟨_, getValidator_eq_ok_iff.mp (getValidator_setValidator_self run.nextOk),
      retired.unslashed, rfl, rfl, fun executes => absurd executes ?_⟩
    rw [hasExecutionWithdrawalCredential_iff, run.blsPrefix]
    decide
  · exact ⟨v, read_setValidator run.nextOk changed read, .refl retired.unslashed⟩

private theorem retiredStep_depositRequest {i : ValidatorIndex} {electra : .pectra ≤ f}
    {x : DepositRequest} (ok : processDepositRequest s electra x = .ok t) : RetiredStep i s t :=
  retiredStep_of_eq (slot_of_writes (writesRegistry_processDepositRequest ok))
    (validators_processDepositRequest ok) (balances_processDepositRequest ok)
    (SamePendingQueue.depositRequest ok)

private theorem retiredStep_withdrawalRequest {i : ValidatorIndex} {electra : .pectra ≤ f}
    {x : WithdrawalRequest} (ok : processWithdrawalRequest c s electra x = .ok t) :
    RetiredStep i s t := by
  refine RecordStep.retiredStep ?_ (.of_eq (.withdrawalRequest ok))
  rcases withdrawalRequest_cases ok with rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, requested⟩
  · exact .refl _
  · exact recordStep_initiateValidatorExit exited
  · have kept := requestPartialWithdrawal_kept requested
    exact recordStep_of_eq (slot_of_writes (writesRegistry_requestPartialWithdrawal requested))
      kept.1 kept.2.1

/-- A consolidation request needs a source with no exit, so it leaves a retired validator alone. -/
private theorem retiredStep_consolidation {i : ValidatorIndex} {electra : .pectra ≤ f}
    {x : ConsolidationRequest} (ok : processConsolidationRequest c s electra x = .ok t) :
    RetiredStep i s t := by
  have slot := slot_of_writes (writesRegistry_processConsolidationRequest ok)
  rcases consolidationRequest_cases ok with rfl | ⟨j, z, accepted, switched⟩ |
    ⟨j, z, k, target, accepted, queued⟩
  · exact .refl _
  · refine RecordStep.retiredStep ⟨slot, fun v read retired => ?_⟩
      (.of_eq (.compounding switched))
    have other : i ≠ j := by
      rintro rfl
      cases Option.some.inj (read.symm.trans accepted.found)
      have valid := accepted.valid
      simp only [isValidSwitchToCompoundingRequest, Bool.and_eq_true, beq_iff_eq] at valid
      exact retired.exitSet valid.2
    obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps switched
    refine ⟨by
      rw [queueExcessActiveBalance_validators run.queuedOk]
      exact read_setValidator run.switchedOk other read, Nat.le_of_eq ?_⟩
    have apart : j.toNat ≠ i.toNat := fun same => other (UInt64.toNat_inj.mp same).symm
    have low : run.queued.balances.data[i.toNat]? = run.switched.balances.data[i.toNat]? := by
      obtain ⟨queue, queueEq⟩ := queueExcessActiveBalance_steps run.queuedOk
      rw [queueEq, queue.balances_result]
      by_cases above : p.MIN_ACTIVATION_BALANCE < queue.balance
      · simp only [above, ↓reduceIte]
        obtain ⟨_, lowered⟩ := setBalance_ok (queue.loweredOk above)
        rw [lowered]
        simp [BeaconState.putBalance, apart]
      · simp only [above, ↓reduceIte]
    simp only [actualBalanceAt, low, balances_setValidator run.switchedOk]
  · refine ⟨slot, fun v read retired held => ?_⟩
    have other : i ≠ j := by
      rintro rfl
      cases Option.some.inj (read.symm.trans accepted.sourceAt)
      exact retired.exitSet accepted.sourceStays
    obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
    refine ⟨⟨v, read_setValidator (s := run.churn.result.1) (t := run.written) run.writtenOk
      other read, .refl retired.unslashed⟩, ?_,
      Nat.le_of_eq (actualBalanceAt_of_balances (queueConsolidation_balances queued)).symm⟩
    intro electra' pending member
    obtain ⟨_, written⟩ := setValidator_ok run.writtenOk
    have grown : (run.result.pendingConsolidations electra').data.toList =
        (s.pendingConsolidations electra').data.toList ++ [⟨j, k⟩] := by
      have appended := appendWithinLimit_data run.pendingOk
      have same : run.written.pendingConsolidations = s.pendingConsolidations := by
        rw [written]
        rfl
      rw [same] at appended
      exact (congrArg Array.toList appended).trans (by simp)
    rw [grown, List.mem_append, List.mem_singleton] at member
    rcases member with member | rfl
    · exact held electra' pending member
    · exact other.symm

private theorem retiredStep_exitRequest {i : ValidatorIndex} {pq : .pq ≤ f}
    {x : VoluntaryExitRequest} (ok : processVoluntaryExitRequest c s pq x = .ok t) :
    RetiredStep i s t := by
  refine RecordStep.retiredStep ?_ (.of_eq (.voluntaryExitRequest ok))
  rcases voluntaryExitRequest_cases ok with rfl | ⟨_, _, _, exited⟩
  · exact .refl _
  · exact recordStep_initiateValidatorExit exited

private theorem retiredStep_requests {i : ValidatorIndex} {body : BeaconBlockBody p f}
    {during : .pectra ≤ f ∧ f < .glamsterdam}
    (ok : processExecutionRequests c s body during = .ok t) : RetiredStep i s t :=
  processExecutionRequests_step_of (RetiredStep i) .refl .trans retiredStep_depositRequest
    retiredStep_withdrawalRequest retiredStep_consolidation ok

/-- From Gloas the requests of the parent payload run first, and leave a retired validator alone. -/
private theorem retiredStep_parent {i : ValidatorIndex} {gloas : .glamsterdam ≤ f}
    {body : BeaconBlockBody p f} (ok : processParentExecutionPayload c K s gloas body = .ok t) :
    RetiredStep i s t := by
  rcases processParentExecutionPayload_ok ok with ⟨-, -, rfl⟩ |
    ⟨-, settled, _, _, _, _, x, v, y, _, _, settledOk, deposits, withdrawals, consolidations,
      builderDeposits, builderExits, -, exits, -, rfl⟩
  · exact .refl _
  have first : RetiredStep i s settled := by
    rw [settleParentPayment_eq settledOk]
    exact retiredStep_of_eq rfl rfl rfl rfl
  refine first.trans <|
    (retiredStep_foldlM (fun _ _ _ ok => retiredStep_depositRequest ok) deposits).trans <|
    (retiredStep_foldlM (fun _ _ _ ok => retiredStep_withdrawalRequest ok) withdrawals).trans <|
    (retiredStep_foldlM (fun _ _ _ ok => retiredStep_consolidation ok) consolidations).trans <|
    (retiredStep_foldlM (fun _ _ _ ok => ?_) builderDeposits).trans <|
    (retiredStep_foldlM (fun _ _ _ ok => ?_) builderExits).trans <|
    (RetiredStep.trans (t := { x with validatorPqRegistrations := v, builderPqRegistrations := y })
      (retiredStep_of_eq rfl rfl rfl rfl) <|
    (processParentVoluntaryExits_rel (RetiredStep i) .refl .trans retiredStep_exitRequest
      exits).trans (retiredStep_of_eq rfl rfl rfl rfl))
  · obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok
    exact retiredStep_of_eq rfl rfl rfl rfl
  · obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok
    exact retiredStep_of_eq rfl rfl rfl rfl

/-- The operations of a block leave a retired validator alone, or credit it. -/
private theorem retiredStep_operations {i : ValidatorIndex} (electra : .pectra ≤ f)
    {body : BeaconBlockBody p f} {n : Slot} (ok : processOperations c K s body n = .ok t) :
    RetiredStep i s t := by
  obtain ⟨_, _, _, proposers, attesters, attestations, rest⟩ :=
    processOperations_folds_of (RetiredStep i) .refl .trans (retiredStep_deposit electra)
      retiredStep_voluntaryExit retiredStep_blsChange retiredStep_requests ok
  exact (retiredStep_foldlM (fun _ _ _ ok => retiredStep_proposerSlashing ok) proposers).trans <|
    (retiredStep_foldlM (fun _ _ _ ok => retiredStep_attesterSlashing ok) attesters).trans <|
    (retiredStep_foldlM (fun _ _ _ ok => retiredStep_attestation electra ok) attestations).trans
      rest

/-! ## One block -/

/-- A block takes from a retired validator with no seat only the withdrawals that it charges. -/
private theorem block_keeps_retired {E : ExecutionEngine p f} {b : BeaconBlock p f}
    -- The fork is from Electra to Heze, and processing the block takes `s` to `t`.
    (electra : .pectra ≤ f) (early : f < .pq) (ok : processBlock c K E s b = .ok t)
    -- The list `charged` is what the withdrawal step of the block charges.
    {charged : List Withdrawal} (chargedEq : ∀ input : StateBeforeOperationsRun c K E s b,
      ((∃ gloas : .glamsterdam ≤ f, isParentBlockFull input.headed gloas = false) ∧
          charged = []) ∨
        ∃ expected : ExpectedWithdrawals,
          getExpectedWithdrawals input.headed (Nat.le_trans (by decide) electra) = .ok expected ∧
            charged = expected.withdrawals.toList)
    -- Index `i` names a validator, not a builder, and no pending consolidation takes from it.
    {i : ValidatorIndex} (notBuilder : isBuilderIndex i = false) (queue : NotConsolidating i s)
    -- Validator `v` sits at `i`, already exited and withdrawable.
    {v : Validator} (read : s.validators.data[i.toNat]? = some v)
    (retired : Retired (getCurrentEpoch s) v)
    -- After the block, the validator has no seat in the current sync committee.
    (unseated : ∀ w, t.validators.data[i.toNat]? = some w → RecordKept v w → w.pubkey ∉
      (t.currentSyncCommittee ⟨Nat.le_trans (by decide) electra, early⟩).value.pubkeys.toList) :
    -- The validator keeps its record and the slot stays.
    ∃ w, t.validators.data[i.toNat]? = some w ∧ RecordKept v w ∧ NotConsolidating i t ∧
      t.slot = s.slot ∧
      -- The balance falls by no more than the charged withdrawals of the validator.
      actualBalanceAt ⟨f, s⟩ i.toNat ≤ actualBalanceAt ⟨f, t⟩ i.toNat +
        ((charged.filter (·.validatorIndex = i)).map (·.amount.toNat)).sum ∧
      -- Each of them pays the address in its credentials.
      ∀ withdrawal ∈ charged, withdrawal.validatorIndex = i →
        hasExecutionWithdrawalCredential w = true ∧
          withdrawal.address = credentialAddress w.withdrawalCredentials := by
  obtain ⟨run, rfl⟩ := processBlock_ok ok
  have capella : .shapella ≤ f := Nat.le_trans (by decide) electra
  -- The steps before the withdrawals.
  have head : RetiredStep i s run.input.headed := by
    refine RetiredStep.trans (t := run.input.parented) ?_ ?_
    · by_cases gloas : .glamsterdam ≤ f
      · exact retiredStep_parent (run.input.parentedOk gloas)
      · rw [run.input.parentedBefore (Nat.lt_of_not_le gloas)]
        exact .refl _
    · obtain ⟨_, _, headed⟩ := processBlockHeader_eq run.input.headedOk
      rw [headed]
      exact retiredStep_of_eq rfl rfl rfl rfl
  -- The steps between the withdrawals and the sync aggregate.
  have middle : RetiredStep i run.input.executed run.operated := by
    refine RetiredStep.trans (t := run.input.revealed) ?_
      (RetiredStep.trans (t := run.input.voted) ?_ (retiredStep_operations electra run.operatedOk))
    · obtain ⟨_, revealed⟩ := processRandao_eq run.input.revealedOk
      rw [revealed]
      exact retiredStep_of_eq rfl rfl rfl rfl
    · by_cases voting : f < .hegota
      · obtain ⟨_, _, voted⟩ := processEth1Data_eq (run.input.votedOk voting)
        rw [← voted]
        exact retiredStep_of_eq rfl rfl rfl rfl
      · rw [run.input.votedSkipped (Nat.le_of_not_lt voting)]
        exact .refl _
  -- The sync aggregate writes balances only, and lowers none without a seat.
  have synced := run.syncedOk ⟨Nat.le_trans (by decide) electra, early⟩
  have committees := BlockLedger.processSyncAggregate_kept synced
  obtain ⟨_, onlyBalances⟩ := processSyncAggregate_eq synced
  -- The withdrawals.
  have executedOk := run.input.executedOk (Nat.le_trans (by decide) electra)
  obtain ⟨⟨a, readA, keptA⟩, queueA, lowA⟩ := head.kept v read retired queue
  have epochA : getCurrentEpoch run.input.headed = getCurrentEpoch s := by
    simp only [getCurrentEpoch, head.slot]
  have retiredA : Retired (getCurrentEpoch run.input.headed) a :=
    epochA ▸ keptA.retired retired (UInt64.le_refl _)
  have slotX : run.input.executed.slot = run.input.headed.slot :=
    (frame_processBlockExecution executedOk).slot
  have epochX : getCurrentEpoch run.input.executed = getCurrentEpoch run.input.headed := by
    simp only [getCurrentEpoch, slotX]
  obtain ⟨⟨w, readW, keptW⟩, queueW, lowW⟩ := middle.kept a
    (by rw [processBlockExecution_validators executedOk]; exact readA) (epochX ▸ retiredA)
    (.of_eq (.blockExecution executedOk) queueA)
  have readSynced : run.synced.validators.data[i.toNat]? = some w := by
    rw [committees.1]
    exact readW
  have lowSync : actualBalanceAt ⟨f, run.operated⟩ i.toNat ≤
      actualBalanceAt ⟨f, run.result⟩ i.toNat :=
    BalanceNotLowered.actualBalanceAt_le (balanceRises_processSyncAggregate_of_unseated synced
      readW (by rw [← committees.2]; exact unseated w readSynced (keptA.trans keptW)))
  obtain ⟨execution, executionEq⟩ := processBlockExecution_ok executedOk
  have lowExecution : actualBalanceAt ⟨f, run.input.executed⟩ i.toNat =
      actualBalanceAt ⟨f, execution.withdrawn⟩ i.toNat := by
    rw [executionEq]
    rfl
  have withdrawn := execution.withdrawnOk capella
  -- The withdrawal step takes at most the charged list from the validator, to its address.
  have charges : actualBalanceAt ⟨f, run.input.headed⟩ i.toNat ≤
      actualBalanceAt ⟨f, execution.withdrawn⟩ i.toNat +
        ((charged.filter (·.validatorIndex = i)).map (·.amount.toNat)).sum ∧
      ∀ withdrawal ∈ charged, withdrawal.validatorIndex = i →
        hasExecutionWithdrawalCredential a = true ∧
          withdrawal.address = credentialAddress a.withdrawalCredentials := by
    rcases chargedEq run.input with ⟨⟨gloas, empty⟩, rfl⟩ | ⟨expected, found, rfl⟩
    · have same : run.input.headed = execution.withdrawn := Except.ok.inj
        ((processWithdrawals_of_parentEmpty _ gloas empty).symm.trans withdrawn)
      rw [← same]
      exact ⟨Nat.le_add_right _ _, fun _ member => by cases member⟩
    refine ⟨?_, fun withdrawal member named => ?_⟩
    · cases held : run.input.headed.balances.data[i.toNat]? with
      | none => simp [actualBalanceAt, held]
      | some balance =>
        rcases processWithdrawals_balance_any_fork withdrawn with ⟨-, same⟩ | ⟨_, found', fall⟩
        · rw [same]
          exact Nat.le_add_right _ _
        cases found.symm.trans found'
        have value := (fall (.inr notBuilder) held).2
        have total : withdrawnFrom expected.withdrawals i =
            ((expected.withdrawals.toList.filter (·.validatorIndex = i)).map
              (·.amount.toNat)).sum := rfl
        simp only [actualBalanceAt, held, value, Option.map_some, Option.getD_some]
        omega
    · rcases getExpectedWithdrawals_address found withdrawal (Array.mem_toList_iff.mp member) with
        ⟨-, builder⟩ | ⟨z, located, address, exitOrAddress⟩
      · rw [named, notBuilder] at builder
        cases builder
      rw [named] at located
      cases Option.some.inj (readA.symm.trans (getValidator_eq_ok_iff.mp located))
      refine ⟨?_, address⟩
      rcases exitOrAddress with far | named
      · exact absurd far retiredA.exitSet
      · simpa only [hasWithdrawalAddress, electra, ↓reduceIte] using named
  have slotSynced : run.synced.slot = run.operated.slot := by rw [onlyBalances]
  have queueSynced : run.synced.pendingConsolidations = run.operated.pendingConsolidations := by
    rw [onlyBalances]
  refine ⟨w, readSynced, keptA.trans keptW, .of_eq queueSynced queueW,
    slotSynced.trans (middle.slot.trans (slotX.trans head.slot)), by omega,
    fun withdrawal member named => keptW.transfer (charges.2 withdrawal member named)⟩

/-! ## One slot -/

/-- No stage of an epoch takes balance from a retired validator that no consolidation names. -/
private theorem stage_balance_le {k : EpochStage} (edge : EpochStage.Edge c K k s t)
    (electra : .pectra ≤ f) {i : ValidatorIndex} {v : Validator}
    (read : s.validators.data[i.toNat]? = some v) (retired : Retired (getCurrentEpoch s) v)
    (queue : NotConsolidating i s) (indexable : s.RegistryIndexable) :
    actualBalanceAt ⟨f, s⟩ i.toNat ≤ actualBalanceAt ⟨f, t⟩ i.toNat := by
  have inside := (Array.getElem?_eq_some_iff.mp read).1
  by_cases other : k ≠ .rewards ∧ k ≠ .registry ∧ k ≠ .slashings ∧
      k ≠ .pendingDeposits ∧ k ≠ .pendingConsolidations ∧ k ≠ .effectiveBalances
  · exact Nat.le_of_eq (actualBalanceAt_of_balances (edge.balances_eq other)).symm
  cases k
  case rewards =>
    cases held : s.balances.data[i.toNat]? with
    | none => simp [actualBalanceAt, held]
    | some balance =>
      -- The validator exited by the previous epoch, so it is not eligible there.
      have exited := UInt64.lt_iff_toNat_lt.mp retired.exited
      have previous : v.exitEpoch ≤ getPreviousEpoch s := by
        rw [UInt64.le_iff_toNat_le, getPreviousEpoch_toNat]
        omega
      have inactive : isActiveValidator v (getPreviousEpoch s) = false := by
        simp only [isActiveValidator, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        exact .inr (UInt64.not_lt.mpr previous)
      have ineligible : isEligibleValidator (getPreviousEpoch s) v = .ok false := by
        simp [isEligibleValidator, inactive, retired.unslashed, pure, Except.pure]
      rw [actualBalanceAt, actualBalanceAt, held, rewardsAltair_ineligible_balance
        (Nat.le_trans (by decide) electra) indexable edge read ineligible held]
  case registry =>
    exact Nat.le_of_eq (actualBalanceAt_of_balances (processRegistryUpdates_balances edge)).symm
  case slashings =>
    obtain ⟨_, _, -, -, -, entries⟩ := processSlashings_balances_toNat_of_electra electra
      indexable edge
    obtain ⟨w, readW, value⟩ := (entries i.toNat).1 inside
    cases Option.some.inj (read.symm.trans readW)
    have notDue : ¬ SlashingPenaltyDue p (getCurrentEpoch s) v := by
      intro due
      have slashed := due.1
      rw [retired.unslashed] at slashed
      cases slashed
    simp only [notDue, ↓reduceIte, Nat.sub_zero] at value
    have same : (t.balances.data[i.toNat]?.map UInt64.toNat).getD 0 =
        (s.balances.data[i.toNat]?.map UInt64.toNat).getD 0 := by rw [value]
    exact Nat.le_of_eq same.symm
  case pendingDeposits =>
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
    exact (processPendingDeposits_balanceNotLowered edge inside).2.1.actualBalanceAt_le
  case pendingConsolidations =>
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
    exact (processPendingConsolidations_balanceNotLowered edge fun pending member same =>
      queue electra pending (by simpa using member) (UInt64.toNat_inj.mp same)).actualBalanceAt_le
  case effectiveBalances =>
    exact Nat.le_of_eq
      (actualBalanceAt_of_balances (processEffectiveBalanceUpdates_balances edge)).symm
  all_goals exact absurd ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩ other

/-- No stage of an epoch queues a consolidation. -/
private theorem stage_notConsolidating {k : EpochStage} (edge : EpochStage.Edge c K k s t)
    {i : ValidatorIndex} (queue : NotConsolidating i s) : NotConsolidating i t := by
  by_cases consolidations : k = .pendingConsolidations
  · subst consolidations
    intro electra pending member
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
    rw [processPendingConsolidations_queue edge] at member
    exact queue electra pending ((List.dropWhile_sublist _).mem member)
  · exact .of_eq (edge.samePendingQueue consolidations) queue

/-- What a slot keeps of the validator `v` at `i`, across the forks from Electra to Heze. -/
private structure SlotKept (i : ValidatorIndex) (v : Validator) (x y : ForkedBeaconState p) :
    Prop where
  found : ∃ w, y.state.validators.data[i.toNat]? = some w ∧ RecordKept v w
  queue : NotConsolidating i y.state
  low : actualBalanceAt x i.toNat ≤ actualBalanceAt y i.toNat

/-- An epoch takes nothing from a retired validator, and keeps its record. -/
private theorem slotKept_processEpoch (electra : .pectra ≤ f) (invariant : Invariant s)
    {i : ValidatorIndex} {v : Validator} (read : s.validators.data[i.toNat]? = some v)
    (retired : Retired (getCurrentEpoch s) v) (queue : NotConsolidating i s)
    (ok : processEpoch c K s = .ok t) : SlotKept i v ⟨f, s⟩ ⟨f, t⟩ := by
  have trace := processEpoch_trace ok
  -- Each stage keeps the validator retired and unconsolidating, and lowers no balance of it.
  let Kept (a b : BeaconState p f) : Prop := NotConsolidating i a →
    (∃ w, a.validators.data[i.toNat]? = some w ∧ Retired (getCurrentEpoch a) w) →
    a.RegistryIndexable → NotConsolidating i b ∧
      (∃ w, b.validators.data[i.toNat]? = some w ∧ Retired (getCurrentEpoch b) w) ∧
      b.RegistryIndexable ∧ actualBalanceAt ⟨f, a⟩ i.toNat ≤ actualBalanceAt ⟨f, b⟩ i.toNat
  have whole : Kept s t := by
    refine trace.transport Kept (fun _ queue found indexable =>
      ⟨queue, found, indexable, Nat.le_refl _⟩) (fun one two queue found indexable => ?_) ?_
    · obtain ⟨queue, found, indexable, low⟩ := one queue found indexable
      obtain ⟨queue, found, indexable, low'⟩ := two queue found indexable
      exact ⟨queue, found, indexable, Nat.le_trans low low'⟩
    · intro k _ a b stepOk queue ⟨w, readW, retiredW⟩ indexable
      have edge := EpochStage.action_cases.mp stepOk
      have cap : CapStep c a b := .epochTrace (.cons stepOk .nil)
      have epoch : getCurrentEpoch b = getCurrentEpoch a := by
        simp only [getCurrentEpoch, edge.slot_eq]
      obtain ⟨z, readZ, -⟩ := cap.monotone i.toNat w readW
      obtain ⟨unslashed, exitEpoch, withdrawableEpoch⟩ := cap.retired i.toNat w z readW readZ
        (UInt64.le_of_lt retiredW.exited) retiredW.unslashed retiredW.withdrawable
      exact ⟨stage_notConsolidating edge queue, ⟨z, readZ, unslashed,
          by rw [exitEpoch, epoch]; exact retiredW.exited,
          by rw [withdrawableEpoch, epoch]; exact retiredW.withdrawable⟩,
        edge.registryIndexable indexable, stage_balance_le edge electra readW retiredW queue
          indexable⟩
  obtain ⟨queue', -, -, low⟩ := whole queue ⟨v, read, retired⟩ invariant.registryIndexable
  obtain ⟨w, readW, credentials⟩ := processEpochAltair_credentials
    ((processEpoch_of_altair (Nat.le_trans (by decide) electra)).symm.trans ok) read
  obtain ⟨unslashed, exitEpoch, withdrawableEpoch⟩ := (CapStep.epochTrace trace).retired i.toNat
    v w read readW (UInt64.le_of_lt retired.exited) retired.unslashed retired.withdrawable
  exact ⟨⟨w, readW, unslashed, exitEpoch, withdrawableEpoch, fun _ => credentials⟩, queue', low⟩

/-- An upgrade from Electra to Heze keeps the balances. -/
private theorem balances_upgradeNext_of_electra {x : ForkedBeaconState p}
    {y : {y : ForkedBeaconState p // x.fork < y.fork}} (electra : .pectra ≤ x.fork)
    (ok : upgradeNext c K x = .ok y) (early : y.val.fork < .pq) :
    y.val.state.balances.data = x.state.balances.data := by
  obtain ⟨f, s⟩ := x
  change .pectra ≤ f at electra
  cases f
  case pectra =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, upgraded, rfl⟩ := ok
    exact (upgradeToFulu_spec upgraded).2.1
  case fusaka =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, upgraded, rfl⟩ := ok
    exact (upgradeToGloas_spec upgraded).2.1
  case glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, upgraded, rfl⟩ := ok
    cases upgraded
    rfl
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, _, rfl⟩ := ok
    exact absurd early (Nat.lt_irrefl _)
  case pq => exact absurd (Nat.lt_trans y.2 early) (Nat.lt_irrefl _)
  all_goals first | exact absurd electra (by decide) | cases ok

private theorem notConsolidating_upgradeNext {x : ForkedBeaconState p}
    {y : {y : ForkedBeaconState p // x.fork < y.fork}} {i : ValidatorIndex}
    (ok : upgradeNext c K x = .ok y) (queue : NotConsolidating i x.state) :
    NotConsolidating i y.val.state := by
  refine upgradeNext_pending (fun {f} (s : BeaconState p f) => NotConsolidating i s) ?_ ?_ ?_ ?_
    queue ok
  · exact fun _ early electra => absurd electra (Nat.not_le_of_lt early)
  · intro _ _ empty electra pending member
    rw [empty electra] at member
    cases member
  · intro _ _ _ _ electra _ _ _ _ _ same _ queue _ pending member
    rw [same] at member
    exact queue electra pending member
  · intro _ _ _ _ same queue _ pending member
    rw [same] at member
    exact queue _ pending member

/-- One slot, with its epoch transition and its upgrades, takes nothing. -/
private theorem slotKept_advanceSlotAcross {x y : ForkedBeaconState p} (electra : .pectra ≤ x.fork)
    (early : y.fork < .pq) (invariant : Invariant x.state) {i : ValidatorIndex} {v : Validator}
    (read : x.state.validators.data[i.toNat]? = some v)
    (retired : Retired (getCurrentEpoch x.state) v) (queue : NotConsolidating i x.state)
    (ok : advanceSlotAcross c K x = .ok y) : SlotKept i v x y := by
  obtain ⟨f, s⟩ := x
  obtain ⟨m, advanced, upgrades⟩ := bind_ok_iff.mp ok
  obtain ⟨run, rfl⟩ := advanceSlot_steps advanced
  obtain ⟨w, cachedEq⟩ := processSlot_ok run.cachedOk
  have cached : SlotKept i v ⟨f, s⟩ ⟨f, run.cached⟩ :=
    ⟨⟨v, by rw [cachedEq]; exact read, .refl retired.unslashed⟩,
      .of_eq (by rw [cachedEq]; rfl) queue, by rw [cachedEq]; rfl⟩
  have epoched : SlotKept i v ⟨f, s⟩ ⟨f, run.epoched⟩ := by
    rcases processEpochIfLastSlot_cases run.epochedOk with ⟨-, epochOk⟩ | ⟨-, same⟩
    · have step := slotKept_processEpoch electra ((frame_processSlot run.cachedOk).invariant
        invariant) (by rw [cachedEq]; exact read) (by rw [cachedEq]; exact retired)
        cached.queue epochOk
      exact ⟨step.found, step.queue, Nat.le_trans cached.low step.low⟩
    · rw [← same] at cached
      exact cached
  have epoched : SlotKept i v ⟨f, s⟩ ⟨f, run.result⟩ := ⟨epoched.found, epoched.queue, epoched.low⟩
  refine (processUpgrades_induction_within (property := fun z => .pectra ≤ z.fork ∧
    SlotKept i v ⟨f, s⟩ z) (fun {a b} ⟨electraA, kept⟩ upgradeOk within =>
      ⟨Nat.le_trans electraA (Nat.le_of_lt b.2), ?_⟩)
    (forked := ⟨f, run.result⟩) ⟨electra, epoched⟩ upgrades (.inl early)).2
  have balances := balances_upgradeNext_of_electra electraA upgradeOk within
  refine ⟨by rw [upgradeNext_validators_of_electra electraA upgradeOk within]; exact kept.found,
    notConsolidating_upgradeNext upgradeOk kept.queue, Nat.le_trans kept.low (Nat.le_of_eq ?_)⟩
  simp only [actualBalanceAt, balances]

/-! ## The run -/

/-- Along the run, the validator keeps its record and loses balance only to charged withdrawals. -/
private theorem run_keeps_retired {g x y : ForkedBeaconState p}
    -- A run from genesis reaches `x`, then continues to `y`.
    (first : Run c K g x) (genesis : Genesis c K g) (run : Run c K x y)
    -- The run stays from Electra to Heze.
    (electra : .pectra ≤ x.fork) (early : y.fork < .pq)
    -- Index `i` names a validator, not a builder, and no pending consolidation takes from it.
    {i : ValidatorIndex} (notBuilder : isBuilderIndex i = false)
    (queue : NotConsolidating i x.state)
    -- Validator `v` sits at index `i`, retired at `x`.
    {v : Validator} (atStart : x.state.validators.data[i.toNat]? = some v)
    (retired : Retired (getCurrentEpoch x.state) v)
    -- After a block of the run, the validator has no seat in the current sync committee.
    (unseated : ∀ {z : ForkedBeaconState p}, Run c K x z →
      ∀ seated : .altair ≤ z.fork ∧ z.fork < .pq, ∀ w,
        z.state.validators.data[i.toNat]? = some w → RecordKept v w →
          w.pubkey ∉ (z.state.currentSyncCommittee seated).value.pubkeys.toList) :
    -- At `y` the validator keeps its record and the epoch has not gone back.
    ∃ w, y.state.validators.data[i.toNat]? = some w ∧ RecordKept v w ∧
      getCurrentEpoch x.state ≤ getCurrentEpoch y.state ∧ NotConsolidating i y.state ∧
      -- The balance falls by no more than the charged withdrawals of the validator.
      actualBalanceAt x i.toNat ≤ actualBalanceAt y i.toNat +
        (((run.stepList Step.chargedWithdrawals).filter (·.validatorIndex = i)).map
          (·.amount.toNat)).sum ∧
      -- Each of them pays the address in its credentials.
      ∀ withdrawal ∈ run.stepList Step.chargedWithdrawals, withdrawal.validatorIndex = i →
        hasExecutionWithdrawalCredential w = true ∧
          withdrawal.address = credentialAddress w.withdrawalCredentials := by
  induction run with
  | nil =>
    exact ⟨v, atStart, .refl retired.unslashed, UInt64.le_refl _, queue, by simp,
      fun _ member => by cases member⟩
  | @snoc middle last pre step ih =>
    have forks : middle.fork ≤ last.fork := step.chainStep.fork_le
    obtain ⟨w, readW, keptW, epochW, queueW, lowW, paidW⟩ :=
      ih (Nat.lt_of_le_of_lt forks early)
    have retiredW : Retired (getCurrentEpoch middle.state) w := keptW.retired retired epochW
    have electraW : .pectra ≤ middle.fork :=
      Nat.le_trans electra (fork_le_of_chainSteps pre.chainSteps)
    have later : getCurrentEpoch middle.state ≤ getCurrentEpoch last.state :=
      step.chainStep.currentEpoch_le
    simp only [Run.stepList, List.filter_append, List.map_append, List.sum_append,
      List.mem_append]
    cases step with
    | slot ok =>
      have kept := slotKept_advanceSlotAcross electraW early
        (Run.invariant genesis.invariant (first.append pre)) readW retiredW queueW ok
      obtain ⟨z, readZ, keptZ⟩ := kept.found
      refine ⟨z, readZ, keptW.trans keptZ, UInt64.le_trans epochW later, kept.queue, ?_,
        fun withdrawal member named => ?_⟩
      · simp only [Step.chargedWithdrawals, List.filter_nil, List.map_nil, List.sum_nil,
          Nat.add_zero]
        exact Nat.le_trans lowW (Nat.add_le_add_right kept.low _)
      · rcases member with member | member
        · exact keptZ.transfer (paidW withdrawal member named)
        · cases member
    | @block f a b E B due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      have electraF : .pectra ≤ f := electraW
      obtain ⟨z, readZ, keptZ, queueZ, slot, lowZ, paidZ⟩ := block_keeps_retired electraF early
        blockRun.processedOk (fun input => Step.chargedWithdrawals_block (due := due) (ok := ok)
          (Nat.le_trans (by decide) electraF) input) notBuilder queueW readW retiredW
        fun u readU keptU => unseated (pre.snoc (.block E B due ok)) _ u readU (keptW.trans keptU)
      have epoch : getCurrentEpoch blockRun.result = getCurrentEpoch a := by
        simp only [getCurrentEpoch, slot]
      refine ⟨z, readZ, keptW.trans keptZ, by rw [epoch]; exact epochW, queueZ, ?_,
        fun withdrawal member named => ?_⟩
      · have lowBlock : actualBalanceAt ⟨f, a⟩ i.toNat ≤
            actualBalanceAt ⟨f, blockRun.result⟩ i.toNat +
            (((Step.block E B due ok).chargedWithdrawals.filter (·.validatorIndex = i)).map
              (·.amount.toNat)).sum := lowZ
        omega
      · rcases member with member | member
        · exact keptZ.transfer (paidW withdrawal member named)
        · exact paidZ withdrawal member named

/-! ## The result -/

/-- An unslashed validator may withdraw once the withdrawal delay after its exit is over. -/
private theorem withdrawable_of_delay {g x : ForkedBeaconState p} (run : Run c K g x)
    (genesis : Genesis c K g) (early : x.fork < .pq) {i : ℕ} {v : Validator}
    (read : x.state.validators.data[i]? = some v) (unslashed : v.slashed = false)
    (delayed : v.exitEpoch.toNat + c.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
      (getCurrentEpoch x.state).toNat) :
    v.withdrawableEpoch ≤ getCurrentEpoch x.state := by
  rw [UInt64.le_iff_toNat_le]
  rcases run.withdrawable_eq_exit_delay genesis early i v read unslashed with ⟨far, far'⟩ | same
  · rw [far', ← far]
    omega
  · rw [same]
    exact delayed

/-- The queue holds no consolidation out of a validator that may withdraw: it has been served. -/
private theorem notConsolidating_of_withdrawable {g x : ForkedBeaconState p} (run : Run c K g x)
    (genesis : Genesis c K g) (early : x.fork < .pq)
    (delayPositive : 0 < c.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) {i : ValidatorIndex}
    {v : Validator} (read : x.state.validators.data[i.toNat]? = some v)
    (withdrawable : v.withdrawableEpoch ≤ getCurrentEpoch x.state) :
    NotConsolidating i x.state := by
  intro electra pending member source
  have late := ((run.pendingConsolidationsOrdered_of_lt_pq genesis delayPositive early).2
    electra).2 pending member v (by rw [source]; exact read)
  exact absurd (UInt64.le_iff_toNat_le.mp withdrawable) (Nat.not_le_of_lt late.2)

/-- An unslashed exited validator loses balance only to withdrawals to its own address.

The run charges each withdrawal index once, so no withdrawal counts twice. -/
theorem exitedValidator_balance_le_add_withdrawals {preset : Preset} {config : Config}
    {checks : SignatureChecks} {g x y : ForkedBeaconState preset}
    -- A chain from genesis to `x`, then any run of slots and signed blocks to `y`.
    (genesis : Genesis config checks g) (before : Run config checks g x)
    (run : Run config checks x y)
    -- The run starts at Electra or later, and ends before PQ: from Electra to Heze.
    (electra : .pectra ≤ x.fork) (early : y.fork < .pq)
    -- Index `i` is a validator index, not a builder index.
    {i : ValidatorIndex} (notBuilder : isBuilderIndex i = false) {v : Validator}
    -- At `x` the validator `v` sits at index `i`, unslashed.
    (atStart : x.state.validators.data[i.toNat]? = some v) (unslashed : v.slashed = false)
    -- Period `n` starts after the Altair fork epoch.
    {n : ℕ} (periodAfterAltair : config.ALTAIR_FORK_EPOCH.toNat <
      n * preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat)
    -- The validator exited by the start of period `n`.
    (exited : v.exitEpoch.toNat ≤ n * preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat)
    -- Period `n` has finished by `x`.
    (waited : (n + 1) * preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat ≤
      (getCurrentEpoch x.state).toNat)
    -- The withdrawal delay of the configuration is positive.
    (delayPositive : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The withdrawal delay is over at `x`.
    (delayed : v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
      (getCurrentEpoch x.state).toNat) :
    -- At the end it is the validator `w`, still unslashed.
    ∃ w, y.state.validators.data[i.toNat]? = some w ∧ w.slashed = false ∧
      -- It has no seat in the current sync committee.
      (∀ seated : .altair ≤ y.fork ∧ y.fork < .pq,
        w.pubkey ∉ (y.state.currentSyncCommittee seated).value.pubkeys.toList) ∧
      -- The balance falls by no more than the withdrawals that the run charges to it.
      --
      -- From Gloas a block debits the balance, and records the withdrawal for the next payload.
      actualBalanceAt x i.toNat ≤ actualBalanceAt y i.toNat +
        (((run.stepList Step.chargedWithdrawals).filter (·.validatorIndex = i)).map
          (·.amount.toNat)).sum ∧
      -- Each of them pays the address in its credentials.
      ∀ withdrawal ∈ run.stepList Step.chargedWithdrawals, withdrawal.validatorIndex = i →
        hasExecutionWithdrawalCredential w = true ∧
          withdrawal.address = credentialAddress w.withdrawalCredentials := by
  have earlyX : x.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps run.chainSteps) early
  have withdrawable := withdrawable_of_delay before genesis earlyX atStart unslashed delayed
  have retired : Retired (getCurrentEpoch x.state) v := ⟨unslashed, by
    rw [UInt64.lt_iff_toNat_lt]
    rw [Nat.succ_mul] at waited
    omega, withdrawable⟩
  -- Every state of the run lies past period `n`, so the validator has no seat there.
  have unseated {z : ForkedBeaconState preset} (tail : Run config checks x z)
      (seated : .altair ≤ z.fork ∧ z.fork < .pq) (w : Validator)
      (read : z.state.validators.data[i.toNat]? = some w) (kept : RecordKept v w) :
      w.pubkey ∉ (z.state.currentSyncCommittee seated).value.pubkeys.toList :=
    (before.append tail).currentSyncCommittee_not_mem_of_exited genesis seated
      ((before.append tail).pubkeysDistinct genesis seated.2) read periodAfterAltair
      (by rw [kept.exitEpoch]; exact exited)
      (Nat.le_trans waited (UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps
        tail.chainSteps)))
  obtain ⟨w, readW, keptW, -, -, low, paid⟩ := run_keeps_retired before genesis run electra early
    notBuilder (notConsolidating_of_withdrawable before genesis earlyX delayPositive atStart
      withdrawable) atStart retired unseated
  exact ⟨w, readW, keptW.unslashed, fun seated => unseated run seated w readW keptW, low, paid⟩

end EthLib.Consensus
