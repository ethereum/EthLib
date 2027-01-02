module

public import EthLib.Consensus.Proofs.Transition.BlockStep
public import EthLib.Consensus.Proofs.Transition.WithdrawalAmounts
public import EthLib.Consensus.Proofs.Transition.WithdrawalRun
import EthLib.Consensus.Proofs.Containers.State
import EthLib.Consensus.Proofs.Transition.ActivationExitOrder
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.Committees
import EthLib.Consensus.Proofs.Transition.EpochDecomposition
import EthLib.Consensus.Proofs.Transition.EpochUpdates
import EthLib.Consensus.Proofs.Transition.PayloadInputs
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.RetiredValidator
import EthLib.Consensus.Proofs.Transition.SlashedExit
import EthLib.Consensus.Proofs.Transition.ValidatorStep

/-!
# Minimum lock time of staked ether

Staked ether stays locked for a fixed number of epochs after joining.

Until the lock ends, no block pays the validator below the 32 ETH activation floor.
-/

@[expose] public section

namespace EthLib.Consensus


section
open EthLib EthLib.Base EthLib.Base.Uint64 EthLib.Consensus
variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}
  {E : Nat → Prop}

/-- An assigned exit of an unslashed validator comes after its service and the seed lookahead. -/
private def Served (preset : Preset) (config : Config) (v : Validator) : Prop :=
  v.exitEpoch = FAR_FUTURE_EPOCH ∨ v.slashed = true ∨
    v.activationEpoch.toNat + config.SHARD_COMMITTEE_PERIOD.toNat +
      preset.MAX_SEED_LOOKAHEAD.toNat < v.exitEpoch.toNat

/-- A step leaves each validator outside `E` served, if it was so before or is new. -/
private def Keeps (config : Config) (E : Nat → Prop) {f g : Base.Fork} (s : BeaconState preset f)
    (t : BeaconState preset g) : Prop :=
  ∀ (i : Nat) (w : Validator), t.validators.data[i]? = some w → ¬E i →
    (∀ v, s.validators.data[i]? = some v → Served preset config v) → Served preset config w

private theorem Keeps.refl (s : BeaconState preset fork) : Keeps config E s s :=
  fun _ w found _ held => held w found

private theorem Keeps.trans {f g h : Base.Fork} {s : BeaconState preset f}
    {t : BeaconState preset g}
    {u : BeaconState preset h} (one : Keeps config E s t) (two : Keeps config E t u) :
    Keeps config E s u :=
  fun i w found out held => two i w found out fun m read => one i m read out held

private theorem keeps_same {f g : Base.Fork} {s : BeaconState preset f} {t : BeaconState preset g}
    (same : t.validators.data = s.validators.data := by rfl) : Keeps config E s t :=
  fun _ w found _ held => held w (same ▸ found)

private theorem Keeps.fold {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (keeps : ∀ s a t, step s a = .ok t → Keeps config E s t) {xs : List α}
    (ok : xs.foldlM step state = .ok after) : Keeps config E state after :=
  foldlM_ok_rel (Keeps config E) .refl (fun one two => one.trans two) keeps ok

private theorem keeps_setValidatorAt {position : Nat} {old new : Validator}
    (found : state.validators.data[position]? = some old)
    (served : ¬E position → Served preset config old → Served preset config new)
    (set : state.setValidatorAt position new = .ok after) : Keeps config E state after := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  intro i w read out held
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set] at read
  by_cases at_ : i = position
  · subst at_
    rw [Array.getElem?_set_self inside, Option.some.injEq] at read
    exact read ▸ served out (held old found)
  · rw [Array.getElem?_set_ne inside (Ne.symm at_)] at read
    exact held w read

private theorem keeps_setValidator {index : ValidatorIndex} {old new : Validator}
    (found : getValidator state index = .ok old)
    (served : ¬E index.toNat → Served preset config old → Served preset config new)
    (set : state.setValidator index new = .ok after) : Keeps config E state after := by
  rw [setValidator_eq_setValidatorAt] at set
  exact keeps_setValidatorAt (getValidator_eq_ok_iff.mp found) served set

private theorem keeps_push {new : Validator} (exit : new.exitEpoch = FAR_FUTURE_EPOCH)
    (added : after.validators.data = state.validators.data.push new) :
    Keeps config E state after := by
  intro i w read _ held
  rw [added, Array.getElem?_push] at read
  split at read
  · exact .inl (Option.some.inj read ▸ exit)
  · exact held w read

private theorem keeps_increaseBalance {index : ValidatorIndex} {delta : Gwei}
    (ok : increaseBalance state index delta = .ok after) : Keeps config E state after :=
  keeps_same (by rw [increaseBalance_validators ok])

private theorem keeps_decreaseBalance {index : ValidatorIndex} {delta : Gwei}
    (ok : decreaseBalance state index delta = .ok after) : Keeps config E state after :=
  keeps_same (by rw [decreaseBalance_validators ok])

/-- Starting an exit is fine when the validator served, or when it is let out. -/
private theorem keeps_initiateValidatorExit {index : ValidatorIndex}
    (allowed : ¬E index.toNat → ∀ v, getValidator state index = .ok v →
      v.activationEpoch.toNat + config.SHARD_COMMITTEE_PERIOD.toNat ≤
        (getCurrentEpoch state).toNat)
    (ok : initiateValidatorExit config state index = .ok after) : Keeps config E state after := by
  obtain ⟨v, found, ⟨-, rfl⟩ | ⟨-, queued, _, _, queue, -, set⟩⟩ := initiateValidatorExit_ok ok
  · exact .refl _
  have later := exitEpochAndUpdateChurnAtFork_lt queue
  have same := (exitEpochAndUpdateChurnAtFork_validators queue).1
  have first : Keeps config E state queued := keeps_same (by rw [same])
  refine first.trans (keeps_setValidator
    ((getValidator_of_validators_eq same index).trans found) (fun out _ => ?_) set)
  have served := allowed out v found
  refine .inr (.inr ?_)
  dsimp only
  omega

/-- A validator that ends the step slashed needs no excuse. -/
private theorem Keeps.drop {f g : Base.Fork} {s : BeaconState preset f}
    {t : BeaconState preset g} {j : Nat}
    (kept : Keeps config (fun i => E i ∨ i = j) s t)
    (slashed : ∀ w, t.validators.data[j]? = some w → w.slashed = true) : Keeps config E s t := by
  intro i w read out held
  by_cases at_ : i = j
  · exact .inr (.inl (slashed w (at_ ▸ read)))
  · exact kept i w read (fun h => h.elim out at_) held

private theorem keeps_slashValidator {index : ValidatorIndex}
    {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config state index whistleblower = .ok after) :
    Keeps config E state after := by
  obtain ⟨run, done⟩ := slashValidator_ok ok
  have first : Keeps config (fun i => E i ∨ i = index.toNat) state run.exited :=
    keeps_initiateValidatorExit (fun out => absurd (.inr rfl) out) run.exitedOk
  have second := first.trans (keeps_setValidator run.validatorOk
    (fun out => absurd (.inr rfl) out) run.markedOk)
  have marked : Keeps config E state run.marked := second.drop fun w read => by
    have now := getValidator_setValidator_self run.markedOk
    rw [getValidator_eq_ok_iff.mpr read, Except.ok.injEq] at now
    rw [now]
  have paid : Keeps config E run.marked run.whistleblowerPaid :=
    ((keeps_same (s := run.marked) (t := { run.marked with slashings := run.slashings })).trans
      (keeps_decreaseBalance run.loweredOk)).trans
      ((keeps_increaseBalance run.raisedOk).trans (keeps_increaseBalance run.whistleblowerPaidOk))
  exact (marked.trans paid).trans (keeps_same (by rw [done, run.validators_result]))
end

section
open EthLib EthLib.Base EthLib.Base.Uint64 EthLib.Consensus
variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}
  {E : Nat → Prop}

private theorem Served.of_eq {old new : Validator}
    (activation : new.activationEpoch = old.activationEpoch)
    (exit : new.exitEpoch = old.exitEpoch) (slashed : new.slashed = old.slashed)
    (held : Served preset config old) : Served preset config new := by
  simpa only [Served, activation, exit, slashed] using held

private theorem keeps_processProposerSlashing {slashing : ProposerSlashing}
    (ok : processProposerSlashing config checks state slashing = .ok after) :
    Keeps config E state after :=
  keeps_slashValidator (slashValidator_of_processProposerSlashing ok)

private theorem keeps_processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (ok : processAttesterSlashing config checks state slashing = .ok after) :
    Keeps config E state after :=
  foldlM_slashIfSlashable_rel (Keeps config E) .refl (fun one two => one.trans two)
    (fun _ _ slashed => keeps_slashValidator slashed)
    (foldlM_slashIfSlashable_of_processAttesterSlashing ok)

private theorem keeps_processAttestation {parentSlot : Slot} {attestation : Attestation preset fork}
    (ok : processAttestation config checks state parentSlot attestation = .ok after) :
    Keeps config E state after := by
  by_cases altair : .altair ≤ fork
  · rw [processAttestation_of_altair altair] at ok
    obtain ⟨run, rfl⟩ := processAttestationAltair_steps ok
    have flagged : ∀ (current : Bool) (participation : EpochParticipation preset fork),
        Keeps config E state (setEpochParticipation state current participation) := by
      intro current participation
      rw [setEpochParticipation_eq]
      exact keeps_same
    refine (flagged _ _).trans ((keeps_increaseBalance run.raisedOk).trans ?_)
    rw [run.result_writes]
    exact keeps_same
  obtain ⟨_, _, _, _, _, recorded, _⟩ :=
    processAttestation_records (Nat.lt_of_not_le altair) ok
  have kept := recordPendingAttestation_ok recorded
  split at kept <;>
  · obtain ⟨_, rest⟩ := kept
    exact keeps_same (by rw [← rest])

private theorem keeps_applyPendingDeposit {deposit : PendingDeposit}
    (ok : applyPendingDeposit config checks state deposit = .ok after) :
    Keeps config E state after := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · exact .refl _
  · exact keeps_increaseBalance raised
  · refine keeps_push ?_ (addValidatorToRegistry_validators_eq_push added)
    rfl

private theorem keeps_applyDeposit {pubkey : Cryptography.Bls.BLSPubkey} {credentials : Bytes32}
    {amount : Gwei} {signature : Cryptography.Bls.BLSSignature}
    (ok : applyDeposit config checks state pubkey credentials amount signature = .ok after) :
    Keeps config E state after := by
  rcases applyDeposit_cases ok with rfl | ⟨_, _, _, rfl | ⟨-, added⟩, -, rfl⟩ | ⟨before, ok⟩
  · exact .refl _
  · exact keeps_same
  · exact (keeps_push (by rfl) (addValidatorToRegistry_validators_eq_push added)).trans keeps_same
  · exact keeps_applyPendingDeposit ok

private theorem keeps_processDeposit {deposit : Deposit}
    (ok : processDeposit config checks state deposit = .ok after) :
    Keeps config E state after := by
  obtain ⟨_, _, next, _, credited⟩ := processDeposit_ok ok
  exact (keeps_same (s := state) (t := { state with eth1DepositIndex := next })).trans
    (keeps_applyDeposit credited)

private theorem keeps_processVoluntaryExit {signed : SignedVoluntaryExit}
    (ok : processVoluntaryExit config checks state signed = .ok after) :
    Keeps config E state after := by
  obtain ⟨v, found, -, -, -, served, -⟩ := processVoluntaryExit_checks ok
  refine keeps_initiateValidatorExit (fun _ w read => ?_) (processVoluntaryExit_initiates ok)
  rw [found, Except.ok.injEq] at read
  exact read ▸ served

private theorem keeps_processBlsToExecutionChange {signed : SignedBLSToExecutionChange}
    (ok : processBlsToExecutionChange config checks state signed = .ok after) :
    Keeps config E state after := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
  exact keeps_setValidator run.validatorOk (fun _ => .of_eq (by rfl) (by rfl) (by rfl)) run.nextOk

private theorem keeps_processDepositRequest {electra : .pectra ≤ fork} {request : DepositRequest}
    (ok : processDepositRequest state electra request = .ok after) :
    Keeps config E state after := by
  obtain ⟨_, rfl⟩ := processDepositRequest_ok ok
  exact keeps_same

private theorem keeps_processWithdrawalRequest {electra : .pectra ≤ fork}
    {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config state electra request = .ok after) :
    Keeps config E state after := by
  rcases withdrawalRequest_cases ok with rfl | ⟨_, _, accepted, exited⟩ | ⟨_, _, _, _, paid⟩
  · exact .refl _
  · refine keeps_initiateValidatorExit (fun _ w read => ?_) exited
    have same := (getValidator_eq_ok_iff.mp read).symm.trans accepted.found
    exact Option.some.inj same ▸ (canRequestWithdrawal_eq_ok_true_iff.mp accepted.allowed).2.2
  · exact keeps_same (congrArg (·.data) (requestPartialWithdrawal_kept paid).1)

private theorem keeps_processConsolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (ok : processConsolidationRequest config state electra request = .ok after) :
    Keeps config E state after := by
  rcases consolidationRequest_cases ok with
    rfl | ⟨_, _, _, switched⟩ | ⟨_, source, _, _, accepted, queued⟩
  · exact .refl _
  · obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps switched
    obtain ⟨_, queued⟩ := queueExcessActiveBalance_writes run.queuedOk
    rw [SwitchToCompoundingValidatorRun.result, queued]
    exact (keeps_setValidator run.validatorOk (fun _ => .of_eq (by rfl) (by rfl) (by rfl))
      run.switchedOk).trans keeps_same
  · obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
    have early := (computeConsolidationEpochAndUpdateChurn_first run.churned).1
    have served := accepted.served
    refine ((keeps_same (s := state) (t := run.churn.result.1)).trans
      (keeps_setValidator (old := source) (by exact getValidator_eq_ok_iff.mpr accepted.sourceAt)
        (fun _ _ => .inr (.inr ?_)) run.writtenOk)).trans keeps_same
    dsimp only at *
    omega
end

section
open EthLib EthLib.Base EthLib.Base.Uint64 EthLib.Consensus
variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}
  {E : Nat → Prop}

/-- An active validator with no exit, whose effective balance is at most the ejection balance. -/
private def Ejectable (config : Config) (s : BeaconState preset fork) (i : Nat) : Prop :=
  ∃ v, s.validators.data[i]? = some v ∧ v.exitEpoch = FAR_FUTURE_EPOCH ∧
    isActiveValidator v (getCurrentEpoch s) = true ∧ v.effectiveBalance ≤ config.EJECTION_BALANCE

/-- A pass writes an exit only for a validator that is ejectable at its start. -/
private def Pass (config : Config) (s t : BeaconState preset fork) : Prop :=
  t.slot = s.slot ∧ ∀ (i : Nat) (w : Validator), t.validators.data[i]? = some w →
    ∃ v, s.validators.data[i]? = some v ∧ w.effectiveBalance = v.effectiveBalance ∧
      (w.activationEpoch = v.activationEpoch ∨ getCurrentEpoch s < w.activationEpoch) ∧
      (v.slashed = true → w.slashed = true) ∧
      (w.exitEpoch = v.exitEpoch ∨ Ejectable config s i)

private theorem Pass.refl (s : BeaconState preset fork) : Pass config s s :=
  ⟨rfl, fun _ w read => ⟨w, read, rfl, .inl rfl, id, .inl rfl⟩⟩

private theorem Pass.trans {s t u : BeaconState preset fork} (one : Pass config s t)
    (two : Pass config t u) : Pass config s u := by
  refine ⟨two.1.trans one.1, fun i w read => ?_⟩
  obtain ⟨m, readM, balance, activation, slashed, exit⟩ := two.2 i w read
  obtain ⟨v, readV, balance', activation', slashed', exit'⟩ := one.2 i m readM
  have epoch : getCurrentEpoch t = getCurrentEpoch s := by simp only [getCurrentEpoch, one.1]
  rw [epoch] at activation
  refine ⟨v, readV, balance.trans balance', ?_, slashed ∘ slashed', ?_⟩
  · rcases activation with same | late
    · exact same ▸ activation'
    · exact .inr late
  rcases exit' with same | out
  swap
  · exact .inr out
  rcases exit with same' | ⟨n, readN, far, active, low⟩
  · exact .inl (same'.trans same)
  rw [readM, Option.some.injEq] at readN
  subst readN
  rw [epoch] at active
  refine .inr ⟨v, readV, same ▸ far, ?_, balance' ▸ low⟩
  rcases activation' with activation' | late
  · simpa only [isActiveValidator, activation', same] using active
  · exact absurd (activationLe_of_active active) (UInt64.not_le.mpr late)

private theorem pass_setValidatorAt {position : Nat} {old new : Validator}
    -- The existing validator at `position`.
    (found : state.validators.data[position]? = some old)
    -- The effective balance does not change.
    (balance : new.effectiveBalance = old.effectiveBalance)
    -- Activation either stays or moves strictly past the current epoch.
    (activation : new.activationEpoch = old.activationEpoch ∨
      getCurrentEpoch state < new.activationEpoch)
    -- The slashed flag does not change.
    (slashed : new.slashed = old.slashed)
    -- Exit stays unless the validator is ejectable.
    (exit : new.exitEpoch = old.exitEpoch ∨ Ejectable config state position)
    -- Updating the validator succeeds.
    (set : state.setValidatorAt position new = .ok after) :
    -- The registry pass invariant holds.
    Pass config state after := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  refine ⟨rfl, fun i w read => ?_⟩
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set] at read
  by_cases at_ : i = position
  · subst at_
    rw [Array.getElem?_set_self inside, Option.some.injEq] at read
    subst read
    exact ⟨old, found, balance, activation, fun h => slashed.trans h, exit⟩
  · rw [Array.getElem?_set_ne inside (Ne.symm at_)] at read
    exact ⟨w, read, rfl, .inl rfl, id, .inl rfl⟩

private theorem pass_initiateValidatorExit {index : ValidatorIndex} {v : Validator}
    -- The validator is in the registry and eligible for ejection.
    (found : getValidator state index = .ok v)
    (active : isActiveValidator v (getCurrentEpoch state) = true)
    (low : v.effectiveBalance ≤ config.EJECTION_BALANCE)
    (ok : initiateValidatorExit config state index = .ok after) : Pass config state after := by
  obtain ⟨old, read, ⟨-, rfl⟩ | ⟨far, queued, _, _, queue, -, set⟩⟩ := initiateValidatorExit_ok ok
  · exact .refl _
  rw [found, Except.ok.injEq] at read
  subst read
  have same := (exitEpochAndUpdateChurnAtFork_validators queue).1
  have slot : queued.slot = state.slot := by
    obtain ⟨_, _, rfl⟩ := exitEpochAndUpdateChurnAtFork_eq queue
    rfl
  have first : Pass config state queued :=
    ⟨slot, fun i w at_ => ⟨w, by rwa [same] at at_, rfl, .inl rfl, id, .inl rfl⟩⟩
  rw [setValidator_eq_setValidatorAt] at set
  have read := getValidator_eq_ok_iff.mp found
  have readQ : queued.validators.data[index.toNat]? = some v := by rwa [same]
  refine first.trans (pass_setValidatorAt readQ (by rfl) (.inl (by rfl)) (by rfl)
    (.inr ⟨v, readQ, far, ?_, low⟩) set)
  simpa only [getCurrentEpoch, slot] using active

private theorem pass_updateRegistryEntry {index : Nat}
    (ok : updateRegistryEntry config state index = .ok after) : Pass config state after := by
  simp only [updateRegistryEntry, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨v, found, queued, queuedOk, marked, markedOk, ok⟩ := ok
  obtain ⟨_, rfl, -⟩ := queueForActivation_ok queuedOk
  have first := pass_setValidatorAt (config := config) (getValidatorAt_eq_ok_iff.mp found)
    (by rfl) (.inl (by rfl)) (by rfl) (.inl (by rfl)) markedOk
  split at ok
  · rename_i active
    simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨i, converted, exited⟩ := ok
    have indexEq : i.toNat = index := (ofNatChecked_ok_iff.mp (mapError_ok_iff.mp converted)).2
    have set := markedOk
    rw [← indexEq, ← setValidator_eq_setValidatorAt] at set
    simp only [Bool.and_eq_true, decide_eq_true_eq] at active
    exact first.trans (pass_initiateValidatorExit (getValidator_setValidator_self set)
      active.1 active.2 exited)
  · cases ok
    exact first

private theorem pass_updateRegistryEntryElectra {A : Epoch} {index : Nat}
    (late : getCurrentEpoch state < A)
    (ok : updateRegistryEntryElectra config A state index = .ok after) :
    Pass config state after := by
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨v, found, ok⟩ := ok
  have read := getValidatorAt_eq_ok_iff.mp found
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, _, set⟩ := ok
    exact pass_setValidatorAt read (by rfl) (.inl (by rfl)) (by rfl) (.inl (by rfl)) set
  split at ok
  · rename_i active
    simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨i, converted, exited⟩ := ok
    have indexEq : i.toNat = index := (ofNatChecked_ok_iff.mp (mapError_ok_iff.mp converted)).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at active
    exact pass_initiateValidatorExit (getValidator_eq_ok_iff.mpr (by rwa [indexEq]))
      active.1 active.2 exited
  split at ok
  · exact pass_setValidatorAt read (by rfl) (.inr late) (by rfl) (.inl (by rfl))
      (liftAccessor_ok.mp ok)
  · cases ok
    exact .refl _

/-- An activation keeps every exit epoch and slashed flag. -/
private def SameExits (s t : BeaconState preset fork) : Prop :=
  ∀ (i : Nat) (w : Validator), t.validators.data[i]? = some w →
    ∃ v, s.validators.data[i]? = some v ∧ w.exitEpoch = v.exitEpoch ∧ w.slashed = v.slashed

private theorem sameExits_activateValidator {index : ValidatorIndex}
    (ok : activateValidator state index = .ok after) : SameExits state after := by
  simp only [activateValidator, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨old, found, _, _, set⟩ := ok
  rw [setValidator_eq_setValidatorAt] at set
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  intro i w read
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set] at read
  by_cases at_ : i = index.toNat
  · subst at_
    rw [Array.getElem?_set_self inside, Option.some.injEq] at read
    subst read
    exact ⟨old, getValidator_eq_ok_iff.mp found, rfl, rfl⟩
  · rw [Array.getElem?_set_ne inside (Ne.symm at_)] at read
    exact ⟨w, read, rfl, rfl⟩

/-- The registry updates start an exit only for a validator that is ejectable at their start. -/
private theorem registry_exits (ok : processRegistryUpdates config state = .ok after) (i : Nat)
    (w : Validator) (read : after.validators.data[i]? = some w) :
    ∃ v, state.validators.data[i]? = some v ∧ (v.slashed = true → w.slashed = true) ∧
      (w.exitEpoch = v.exitEpoch ∨ Ejectable config state i) := by
  by_cases electra : .pectra ≤ fork
  · have pass := processRegistryUpdates_invariant_of_electra electra (Pass config state)
      (fun A epochOk current index next before step => before.trans
        (pass_updateRegistryEntryElectra (by
          have late := (computeActivationExitEpoch_ok_iff.mp epochOk).2
          simp only [UInt64.lt_iff_toNat_lt, getCurrentEpoch, before.1] at late ⊢
          omega) step)) (.refl state) ok
    obtain ⟨v, readV, -, -, slashed, exit⟩ := pass.2 i w read
    exact ⟨v, readV, slashed, exit⟩
  obtain ⟨updated, _, first, _, activated⟩ :=
    processRegistryUpdates_ok_of_lt_electra (Nat.lt_of_not_le electra) ok
  have pass := foldlM_ok_rel (Pass config) .refl (fun one two => one.trans two)
    (fun _ _ _ ok => pass_updateRegistryEntry ok) first
  have same := foldlM_ok_rel (SameExits (preset := preset) (fork := fork))
    (fun _ _ w at_ => ⟨w, at_, rfl, rfl⟩)
    (fun one two i w at_ => by
      obtain ⟨m, readM, a, b⟩ := two i w at_
      obtain ⟨v, readV, c, d⟩ := one i m readM
      exact ⟨v, readV, a.trans c, b.trans d⟩)
    (fun _ _ _ ok => sameExits_activateValidator ok) activated
  obtain ⟨m, readM, exit, slashed⟩ := same i w read
  obtain ⟨v, readV, -, -, slashed', exit'⟩ := pass.2 i m readM
  exact ⟨v, readV, fun h => slashed.trans (slashed' h), exit'.imp exit.trans id⟩

private theorem keeps_processRegistryUpdates
    (ok : processRegistryUpdates config state = .ok after) :
    Keeps config (Ejectable config state) state after := by
  intro i w read out held
  obtain ⟨v, readV, slashed, exit⟩ := registry_exits ok i w read
  have same := exit.resolve_right out
  obtain ⟨w', read', life⟩ := (registryLifecycle_processRegistryUpdates ok).validators i v readV
  rw [read, Option.some.injEq] at read'
  subst read'
  rcases held v readV with far | flag | served
  · exact .inl (same.trans far)
  · exact .inr (.inl (slashed flag))
  · refine .inr (.inr ?_)
    have assigned : v.activationEpoch ≠ FAR_FUTURE_EPOCH := by
      intro far
      have value : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
      have := v.exitEpoch.toNat_lt
      rw [far] at served
      omega
    rw [same, life.activationEpoch assigned]
    exact served

private theorem keeps_processEffectiveBalanceUpdates
    (ok : processEffectiveBalanceUpdates state = .ok after) : Keeps config E state after := by
  refine processEffectiveBalanceUpdates_induction (Keeps config E state)
    (fun _ _ _ before ok => before.trans ?_) (.refl state) ok
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨_, found, _, _, _, _, set⟩ := ok
  exact keeps_setValidatorAt (getValidatorAt_eq_ok_iff.mp found)
    (fun _ => .of_eq (by rfl) (by rfl) (by rfl)) set

private theorem keeps_processPendingDeposits {electra : .pectra ≤ fork}
    (ok : processPendingDeposits config checks state electra = .ok after) :
    Keeps config E state after := by
  obtain ⟨run, rfl⟩ := processPendingDeposits_applied ok
  exact (Keeps.fold (fun _ _ _ => keeps_applyPendingDeposit) run.applies).trans keeps_same

private theorem keeps_otherStage {stage : EpochStage} (other : stage ≠ .registry)
    (edge : EpochStage.Edge config checks stage state after) : Keeps config E state after := by
  cases stage
  case registry => exact absurd rfl other
  case pendingDeposits =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact keeps_processPendingDeposits edge
    · exact edge ▸ .refl _
  case effectiveBalances => exact keeps_processEffectiveBalanceUpdates edge
  all_goals exact keeps_same (congrArg (·.data) (edge.validators_eq ⟨nofun, nofun, nofun⟩))

/-- An epoch transition starts an exit only by ejecting a validator. -/
private theorem keeps_processEpoch
    (ok : processEpoch config checks state = .ok after) :
    Keeps config (Ejectable config state) state after := by
  obtain ⟨before, next, head, regOk, tail⟩ := processEpoch_cut .registry ok
  have same : before.validators = state.validators ∧ before.slot = state.slot :=
    head.transport (fun a b : BeaconState preset fork =>
        b.validators = a.validators ∧ b.slot = a.slot) (fun _ => ⟨rfl, rfl⟩)
      (fun {_ _ _} one two => ⟨two.1.trans one.1, two.2.trans one.2⟩) fun _ member _ _ ok =>
        ⟨(EpochStage.action_cases.mp ok).validators_eq
          ⟨ne_of_mem_of_not_mem member (by decide), ne_of_mem_of_not_mem member (by decide),
            ne_of_mem_of_not_mem member (by decide)⟩,
          (EpochStage.action_cases.mp ok).slot_eq⟩
  have registry := keeps_processRegistryUpdates (EpochStage.action_cases.mp regOk)
  have out : Ejectable config before = Ejectable config state := by
    funext i
    simp only [Ejectable, same.1, getCurrentEpoch, same.2]
  rw [out] at registry
  refine ((keeps_same (by rw [same.1])).trans registry).trans ?_
  exact tail.transport (Keeps config _) .refl (fun one two => one.trans two)
    fun _ member _ _ ok => keeps_otherStage (ne_of_mem_of_not_mem member (by decide))
      (EpochStage.action_cases.mp ok)

private theorem keeps_advanceSlot
    (ok : advanceSlot config checks state = .ok after) :
    Keeps config (Ejectable config state) state after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have cached : run.cached.validators = state.validators ∧ run.cached.slot = state.slot := by
    rw [cachedEq]
    exact ⟨rfl, rfl⟩
  have out : Ejectable config run.cached = Ejectable config state := by
    funext i
    simp only [Ejectable, cached.1, getCurrentEpoch, cached.2]
  have epoched : Keeps config (Ejectable config state) run.cached run.epoched := by
    obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases run.epochedOk
    · exact out ▸ keeps_processEpoch epochedOk
    · rw [same]
      exact .refl _
  rw [AdvanceSlotRun.result]
  exact ((keeps_same (by rw [cached.1])).trans epoched).trans keeps_same

private theorem keeps_queuePreActivation {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (ok : queuePreActivation state electra index = .ok after) : Keeps config E state after := by
  simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at ok
  obtain ⟨v, found, _, _, _, _, _, lowered, _, set, rfl⟩ := ok
  obtain ⟨_, rfl⟩ := setBalance_ok lowered
  exact ((keeps_same (s := state)).trans (keeps_setValidator (old := v) (by exact found)
    (fun _ => .of_eq (by rfl) (by rfl) (by rfl)) set)).trans keeps_same

private theorem keeps_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (ok : upgradeNext config checks pre = .ok post) :
    Keeps config E pre.state post.val.state :=
  upgradeNext_rel (fun {_ _} s t => Keeps config E s t) (fun one two => one.trans two)
    (fun same => keeps_same same) keeps_queuePreActivation
    (fun queued => by
      obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes queued
      exact keeps_same) ok

private theorem keeps_slot {x y : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks x = .ok y) :
    Keeps config (Ejectable config x.state) x.state y.state := by
  obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
  exact processUpgrades_induction (forked := ⟨x.fork, advanced⟩)
    (property := fun post => Keeps config (Ejectable config x.state) x.state post.state)
    (fun before more => before.trans (keeps_upgradeNext more))
    (keeps_advanceSlot slotOk) upgrades

private theorem keeps_processSyncAggregate {altair : .altair ≤ fork}
    {aggregate : SyncAggregate preset}
    (ok : processSyncAggregate config checks state altair aggregate = .ok after) :
    Keeps config E state after := by
  obtain ⟨_, rfl⟩ := processSyncAggregate_eq ok
  exact keeps_same

private theorem keeps_parentPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (ok : processParentExecutionPayload config checks state gloas body = .ok after) :
    Keeps config E state after :=
  processParentExecutionPayload_step_of (Keeps config E) .refl (fun one two => one.trans two)
    (fun _ same => keeps_same (congrArg (·.data) same))
    (fun ok => keeps_processWithdrawalRequest ok)
    (fun ok => keeps_processConsolidationRequest ok) ok

/-- A block starts an exit only for a validator that served, or that it slashes. -/
private theorem keeps_processBlock {block : BeaconBlock preset fork}
    (ok : processBlock config checks engine state block = .ok after) :
    Keeps config E state after := by
  have trans : ∀ {s t u : BeaconState preset fork}, Keeps config E s t → Keeps config E t u →
      Keeps config E s u := fun one two => one.trans two
  obtain ⟨_, _, -, -, -, first, second, third⟩ := processBlock_parts_of
    (Keeps config E) (Keeps config E) (Keeps config E)
    (fun started => BlockInputLaws.walk
      { refl := .refl
        trans := trans
        parentPayload := keeps_parentPayload
        header := fun ok => by
          obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok
          exact keeps_same
        execution := fun ok => keeps_same (congrArg (·.data) (processBlockExecution_validators ok))
        randao := fun ok => by
          obtain ⟨_, rfl⟩ := processRandao_eq ok
          exact keeps_same
        eth1 := fun ok => by
          obtain ⟨_, _, rest⟩ := processEth1Data_eq ok
          exact keeps_same (by rw [← rest]) } started)
    (fun ok => by
      obtain ⟨_, one, two⟩ := processOperations_parts_of (Keeps config E) (Keeps config E)
        .refl trans keeps_processProposerSlashing keeps_processAttesterSlashing
        keeps_processAttestation .refl trans keeps_processDeposit keeps_processVoluntaryExit
        keeps_processBlsToExecutionChange
        (fun ok => processExecutionRequests_step_of (Keeps config E) .refl trans
          keeps_processDepositRequest keeps_processWithdrawalRequest
          keeps_processConsolidationRequest ok) ok
      exact one.trans two)
    .refl keeps_processSyncAggregate ok
  exact first.trans (second.trans third)
end

section
open EthLib EthLib.Base EthLib.Base.Uint64 EthLib.Consensus
variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}

/-- The withdrawals take nothing from the index, or leave it at least the floor. -/
private def Leaves (index : ValidatorIndex) (floor balance : Nat) (ws : Array Withdrawal) : Prop :=
  withdrawnFrom ws index = 0 ∨ withdrawnFrom ws index + floor ≤ balance

private theorem leaves_all {index : ValidatorIndex} {floor balance : Nat}
    {prior xs : Array Withdrawal}
    (start : Leaves index floor balance prior)
    (step : ∀ k (inside : k < xs.size), xs[k].validatorIndex = index →
      withdrawnFrom (prior ++ xs.extract 0 k) index + xs[k].amount.toNat + floor ≤ balance) :
    Leaves index floor balance (prior ++ xs) := by
  have each : ∀ k, k ≤ xs.size → Leaves index floor balance (prior ++ xs.extract 0 k) := by
    intro k
    induction k with
    | zero => intro _; simpa using start
    | succ k ih =>
      intro inside
      have held := ih (by omega)
      have grown : xs.extract 0 (k + 1) = (xs.extract 0 k).push (xs[k]'(by omega)) := by
        rw [Array.push_extract_getElem (by omega)]
        simp
      unfold Leaves at *
      rw [grown, withdrawnFrom_append, withdrawnFrom_push, ← Nat.add_assoc, ← withdrawnFrom_append]
      by_cases named : (xs[k]'(by omega)).validatorIndex = index
      · rw [ite_eq_left named]
        exact .inr (step k (by omega) named)
      · rwa [ite_eq_right named, Nat.add_zero]
  simpa using each xs.size (Nat.le_refl _)

/-- A payload leaves a validator that may not withdraw at least the activation balance. -/
private theorem payment_floor {capella : .shapella ≤ fork} {expected : ExpectedWithdrawals}
    -- The minimum activation balance fits within the pre-Electra cap.
    (early : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE)
    -- The minimum activation balance fits within the Electra cap.
    (electra : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- The validator registry stays within the spec limit.
    (within : state.RegistryWithinLimit)
    -- The index is a validator index, not a builder index.
    {index : ValidatorIndex} (notBuilder : isBuilderIndex index = false)
    -- Computing the expected withdrawals succeeds.
    (computed : getExpectedWithdrawals state capella = .ok expected)
    -- The validator holds `balance` before withdrawals.
    {balance : Gwei} (found : state.balances.data[index.toNat]? = some balance)
    -- The validator cannot yet withdraw at the current epoch.
    (stays : ∀ v, getValidator state index = .ok v →
      getCurrentEpoch state < v.withdrawableEpoch) :
    -- The expected withdrawals leave the validator at least the activation floor.
    Leaves index preset.MIN_ACTIVATION_BALANCE.toNat balance.toNat expected.withdrawals := by
  obtain ⟨builders, partials, buildersSweep, sweep, _, _, _, _, _, _, _, _, split, -, buildersOk,
    buildersNone, partialsOk, partialsNone, buildersSweepOk, buildersSweepNone, sweepOk⟩ :=
    getExpectedWithdrawals_parts computed
  have read {ws : Array Withdrawal} {left : Gwei}
      (ok : getBalanceAfterWithdrawals state index ws = .ok left) :
      withdrawnFrom ws index + left.toNat = balance.toNat := by
    obtain ⟨other, at_, sum⟩ := getBalanceAfterWithdrawals_ok ok
    rw [found, Option.some.injEq] at at_
    exact at_ ▸ sum
  have one : withdrawnFrom builders index = 0 := by
    by_cases gloas : .glamsterdam ≤ fork
    · refine withdrawnFrom_of_allBuilders (fun withdrawal member => ?_) notBuilder
      obtain ⟨_, -, named, -⟩ := getBuilderWithdrawals_pays (buildersOk gloas) withdrawal member
      rw [named]
      exact isBuilderIndex_convertBuilderIndexToValidatorIndex _
    · rw [(buildersNone (Nat.lt_of_not_le gloas)).1]
      simp [withdrawnFrom]
  have three : withdrawnFrom buildersSweep index = 0 := by
    by_cases gloas : .glamsterdam ≤ fork
    · refine withdrawnFrom_of_allBuilders (fun withdrawal member => ?_) notBuilder
      obtain ⟨k, inside, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp member)
      obtain ⟨_, _, _, named, -⟩ :=
        getBuildersSweepWithdrawals_pays (buildersSweepOk gloas) k inside
      rw [named]
      exact isBuilderIndex_convertBuilderIndexToValidatorIndex _
    · rw [(buildersSweepNone (Nat.lt_of_not_le gloas)).1]
      simp [withdrawnFrom]
  have two : Leaves index preset.MIN_ACTIVATION_BALANCE.toNat balance.toNat
      (builders ++ partials) := by
    by_cases late : .pectra ≤ fork
    · refine leaves_all (.inl one) fun k inside named => ?_
      obtain ⟨pending, -, v, left, -, same, -, leftOk, eligible, amount⟩ :=
        getPendingPartialWithdrawals_pays (partialsOk late) k inside
      rw [← same, named] at leftOk
      have sum := read leftOk
      simp only [isEligibleForPartialWithdrawals, Bool.and_eq_true, decide_eq_true_eq] at eligible
      have above := UInt64.lt_iff_toNat_lt.mp eligible.2
      have taken : partials[k].amount.toNat ≤ left.toNat - preset.MIN_ACTIVATION_BALANCE.toNat := by
        rw [amount, ← UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt eligible.2)]
        change (if left - preset.MIN_ACTIVATION_BALANCE ≤ pending.amount then
          left - preset.MIN_ACTIVATION_BALANCE else pending.amount).toNat ≤ _
        split <;> rename_i hle
        · exact Nat.le_refl _
        · have := mt UInt64.le_iff_toNat_le.mpr hle; omega
      omega
    · rw [(partialsNone (Nat.lt_of_not_le late)).1]
      exact .inl (by simpa using one)
  rw [split]
  refine leaves_all (by
    unfold Leaves at *
    rwa [withdrawnFrom_append, three, Nat.add_zero]) fun k inside named => ?_
  obtain ⟨v, left, readV, leftOk, kind⟩ := (getValidatorsSweepWithdrawals_pays within sweepOk).1
    k inside
  rw [named] at readV leftOk
  have sum := read leftOk
  rcases kind with ⟨full, -⟩ | ⟨-, some_, amount⟩
  · simp only [isFullyWithdrawableValidator, Bool.and_eq_true, decide_eq_true_eq] at full
    exact absurd full.1.2 (UInt64.not_le.mpr (stays v readV))
  · simp only [isPartiallyWithdrawableValidator, Bool.and_eq_true, decide_eq_true_eq] at some_
    have above := UInt64.lt_iff_toNat_lt.mp some_.2
    have large : preset.MIN_ACTIVATION_BALANCE.toNat ≤
        (maxEffectiveBalanceAtFork preset fork v).toNat := by
      apply UInt64.le_iff_toNat_le.mp
      unfold maxEffectiveBalanceAtFork getMaxEffectiveBalance
      split
      · split
        · exact electra
        · exact UInt64.le_refl _
      · exact early
    rw [amount, UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt some_.2)]
    omega

/-- A write of a withdrawable epoch in the step is after the epoch of the state. -/
private def OpensLater (s t : BeaconState preset fork) : Prop :=
  t.slot = s.slot ∧ t.validators.data.size = s.validators.data.size ∧
  ∀ (i : Nat) (w : Validator), t.validators.data[i]? = some w →
    w.withdrawableEpoch ≤ getCurrentEpoch s →
    ∃ v, s.validators.data[i]? = some v ∧ v.withdrawableEpoch = w.withdrawableEpoch

private theorem opensLater_same (validators : after.validators = state.validators := by rfl)
    (slot : after.slot = state.slot := by rfl) : OpensLater state after :=
  ⟨slot, by rw [validators], fun _ w read _ => ⟨w, by rwa [validators] at read, rfl⟩⟩

private theorem OpensLater.refl (s : BeaconState preset fork) : OpensLater s s := opensLater_same

private theorem OpensLater.trans {s t u : BeaconState preset fork} (one : OpensLater s t)
    (two : OpensLater t u) : OpensLater s u := by
  refine ⟨two.1.trans one.1, two.2.1.trans one.2.1, fun i w read open_ => ?_⟩
  obtain ⟨m, readM, same⟩ := two.2.2 i w read (by simpa only [getCurrentEpoch, one.1] using open_)
  obtain ⟨v, readV, same'⟩ := one.2.2 i m readM (same ▸ open_)
  exact ⟨v, readV, same'.trans same⟩

private theorem opensLater_setValidator {index : ValidatorIndex} {old new : Validator}
    (found : getValidator state index = .ok old)
    (later : new.withdrawableEpoch = old.withdrawableEpoch ∨
      getCurrentEpoch state < new.withdrawableEpoch)
    (set : state.setValidator index new = .ok after) : OpensLater state after := by
  rw [setValidator_eq_setValidatorAt] at set
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  refine ⟨rfl, by simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set],
    fun i w read open_ => ?_⟩
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set] at read
  by_cases at_ : i = index.toNat
  · subst at_
    rw [Array.getElem?_set_self inside, Option.some.injEq] at read
    subst read
    refine ⟨old, getValidator_eq_ok_iff.mp found, ?_⟩
    rcases later with same | late
    · exact same.symm
    · exact absurd open_ (UInt64.not_le.mpr late)
  · rw [Array.getElem?_set_ne inside (Ne.symm at_)] at read
    exact ⟨w, read, rfl⟩

private theorem opensLater_initiateValidatorExit {index : ValidatorIndex}
    (ok : initiateValidatorExit config state index = .ok after) : OpensLater state after := by
  obtain ⟨v, found, ⟨-, rfl⟩ | ⟨-, queued, _, _, queue, summed, set⟩⟩ := initiateValidatorExit_ok ok
  · exact .refl _
  have later := exitEpochAndUpdateChurnAtFork_lt queue
  have sum := (addChecked_ok_iff.mp summed).2
  have same := (exitEpochAndUpdateChurnAtFork_validators queue).1
  have slot : queued.slot = state.slot := by
    obtain ⟨_, _, rfl⟩ := exitEpochAndUpdateChurnAtFork_eq queue
    rfl
  refine (opensLater_same (after := queued) same slot).trans (opensLater_setValidator
    ((getValidator_of_validators_eq same index).trans found) (.inr ?_) set)
  simp only [UInt64.lt_iff_toNat_lt, getCurrentEpoch, slot] at later ⊢
  omega

private theorem opensLater_parentPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (ok : processParentExecutionPayload config checks state gloas body = .ok after) :
    OpensLater state after :=
  processParentExecutionPayload_step_of OpensLater .refl (fun one two => one.trans two)
    (fun frame same => opensLater_same same frame.slot)
    (fun {s t _ _} ok => by
      rcases withdrawalRequest_cases ok with rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, accepted, paid⟩
      · exact .refl _
      · exact opensLater_initiateValidatorExit exited
      · exact opensLater_same (requestPartialWithdrawal_kept paid).1
          (frame_requestPartialWithdrawal accepted.lt_size paid).slot)
    (fun {s t _ _} ok => by
      rcases consolidationRequest_cases ok with
        rfl | ⟨_, _, _, switched⟩ | ⟨_, source, _, _, accepted, queued⟩
      · exact .refl _
      · obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps switched
        obtain ⟨_, queued⟩ := queueExcessActiveBalance_writes run.queuedOk
        rw [SwitchToCompoundingValidatorRun.result, queued]
        exact (opensLater_setValidator run.validatorOk (.inl (by rfl)) run.switchedOk).trans
          opensLater_same
      · obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
        have early := (computeConsolidationEpochAndUpdateChurn_first run.churned).1
        have sum := (addChecked_ok_iff.mp run.withdrawalOk).2
        refine ((opensLater_same (state := s) (after := run.churn.result.1)).trans
          (opensLater_setValidator (old := source)
            (by exact getValidator_eq_ok_iff.mpr accepted.sourceAt) (.inr ?_)
            run.writtenOk)).trans opensLater_same
        change getCurrentEpoch s < run.withdrawal
        rw [UInt64.lt_iff_toNat_lt]
        omega) ok

/-- The steps of a block up to its header open no withdrawal at the epoch of the block. -/
private theorem opensLater_headed {block : BeaconBlock preset fork}
    (input : StateBeforeOperationsRun config checks engine state block) :
    OpensLater state input.headed := by
  have first : OpensLater state input.parented := by
    by_cases gloas : .glamsterdam ≤ fork
    · exact opensLater_parentPayload (input.parentedOk gloas)
    · rw [input.parentedBefore (Nat.lt_of_not_le gloas)]
      exact .refl _
  obtain ⟨_, _, same⟩ := processBlockHeader_eq input.headedOk
  rw [same]
  exact first.trans opensLater_same

private theorem chargedWithdrawals_block {signed : SignedBeaconBlock preset fork}
    -- No upgrade is due at `state`.
    {due : upgradeDue config ⟨fork, state⟩ = false}
    -- Applying the signed block succeeds.
    {ok : applySignedBlock config checks engine state signed true = .ok after}
    -- The fork is Capella or later.
    (capella : .shapella ≤ fork)
    -- The pre-operations run of the block.
    (input : StateBeforeOperationsRun config checks engine state signed.message) :
    -- Either Gloas sees an empty parent and charges no withdrawals,
    (∃ gloas : .glamsterdam ≤ fork, isParentBlockFull input.headed gloas = false ∧
        (Step.block (config := config) (checks := checks) engine signed due ok
          ).chargedWithdrawals = []) ∨
      -- or the charged withdrawals equal the expected withdrawals of the headed state.
      ∃ expected : ExpectedWithdrawals,
        -- Expected withdrawals succeed on the headed state.
        getExpectedWithdrawals input.headed capella = .ok expected ∧
        -- The block charges those withdrawals.
        (Step.block (config := config) (checks := checks) engine signed due ok
          ).chargedWithdrawals = expected.withdrawals.toList := by
  obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
  by_cases gloas : .glamsterdam ≤ fork
  · obtain ⟨parented, headed, withdrawn, payload, parentOk, headerOk, withdrawalsOk, -, -,
        recorded⟩ := payloadExpectedWithdrawals_processBlock gloas blockRun.processedOk
    obtain rfl := Except.ok.inj ((input.parentedOk gloas).symm.trans parentOk)
    obtain rfl := Except.ok.inj (input.headedOk.symm.trans headerOk)
    have fullIff := isParentBlockFull_iff_of_processBlock (gloas := gloas) blockRun.processedOk
      parentOk headerOk
    by_cases full : isParentBlockFull input.headed gloas = true
    · obtain ⟨expected, found, -, recW⟩ := processWithdrawals_recorded gloas full withdrawalsOk
      refine .inr ⟨expected, found, ?_⟩
      simp only [Step.chargedWithdrawals, capella, gloas, ↓reduceDIte, fullIff.mp full, ↓reduceIte]
      have recEq :
          (blockRun.result.payloadExpectedWithdrawals gloas).data = expected.withdrawals := by
        change (blockRun.processed.payloadExpectedWithdrawals gloas).data = expected.withdrawals
        rw [recorded, recW]
      rw [recEq]
    · refine .inl ⟨gloas, Bool.eq_false_iff.mpr full, ?_⟩
      simp only [Step.chargedWithdrawals, capella, gloas, ↓reduceDIte,
        show ¬((signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
          (state.latestExecutionPayloadBid gloas).blockHash) from fun h => full (fullIff.mpr h),
        ↓reduceIte]
  · have lt := Nat.lt_of_not_le gloas
    obtain ⟨exec, -⟩ :=
      processBlockExecution_ok (input.executedOk (Nat.le_trans (by decide) capella))
    obtain ⟨expected, found, same, -⟩ := processWithdrawals_expected lt (exec.withdrawnOk capella)
    refine .inr ⟨expected, found, ?_⟩
    simp only [Step.chargedWithdrawals, capella, gloas, ↓reduceDIte]
    exact congrArg Array.toList same

/-- A block takes from a validator that may not withdraw only what lies above the floor. -/
private theorem block_floor {signed : SignedBeaconBlock preset fork}
    -- The minimum activation balance fits within the pre-Electra cap.
    (early : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE)
    -- The minimum activation balance fits within the Electra cap.
    (electra : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- The preset registry limit fits below the builder-index flag.
    (limit : preset.VALIDATOR_REGISTRY_LIMIT.toNat ≤ 2 ^ 40)
    -- The validator registry stays within the spec limit.
    (within : state.RegistryWithinLimit)
    -- No upgrade is due at `state`.
    {due : upgradeDue config ⟨fork, state⟩ = false}
    -- Applying the signed block succeeds.
    {ok : applySignedBlock config checks engine state signed true = .ok after}
    -- The pre-operations run of the block.
    (input : StateBeforeOperationsRun config checks engine state signed.message)
    -- The validator index lies in the registry.
    {index : ValidatorIndex} (member : index.toNat < state.validators.data.size)
    -- The validator holds `balance` after the header step.
    {balance : Gwei} (found : input.headed.balances.data[index.toNat]? = some balance)
    -- The validator cannot yet withdraw at the current epoch.
    (stays : ∀ v, state.validators.data[index.toNat]? = some v →
      getCurrentEpoch state < v.withdrawableEpoch) :
    -- The block's charged withdrawals leave the validator at least the activation floor.
    Leaves index preset.MIN_ACTIVATION_BALANCE.toNat balance.toNat
      (Step.block (config := config) (checks := checks) engine signed due ok
        ).chargedWithdrawals.toArray := by
  by_cases capella : .shapella ≤ fork
  swap
  · refine .inl ?_
    simp [Step.chargedWithdrawals, capella, withdrawnFrom]
  obtain ⟨slot, size, opens⟩ := opensLater_headed input
  rcases chargedWithdrawals_block (due := due) (ok := ok) capella input with
    ⟨_, -, empty⟩ | ⟨expected, expectedOk, charged⟩
  · rw [empty]
    exact .inl (by simp [withdrawnFrom])
  · rw [charged]
    have withinH : input.headed.RegistryWithinLimit := by
      unfold BeaconState.RegistryWithinLimit at within ⊢
      rwa [size]
    refine payment_floor early electra withinH
      (isBuilderIndex_eq_false_of_registry within limit member) expectedOk found fun v read => ?_
    refine UInt64.not_le.mp fun open_ => ?_
    have epoch : getCurrentEpoch input.headed = getCurrentEpoch state := by
      simp only [getCurrentEpoch, slot]
    obtain ⟨u, readU, same⟩ := opens _ v (getValidator_eq_ok_iff.mp read) (epoch ▸ open_)
    exact absurd (epoch ▸ open_) (UInt64.not_le.mpr (same ▸ stays u readU))
end

section
open EthLib EthLib.Base EthLib.Base.Uint64 EthLib.Consensus
variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}
  {E : Nat → Prop}

/-- A slot of the run starts with this validator ejectable. -/
private def EjectedIn {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (i : Nat) : Prop :=
  ∃ (m n : ForkedBeaconState preset) (ok : advanceSlotAcross config checks m = .ok n),
    run.Contains (.slot ok) ∧ Ejectable config m.state i

private theorem Keeps.mono {F : Nat → Prop} {f g : Base.Fork} {s : BeaconState preset f}
    {t : BeaconState preset g} (kept : Keeps config E s t) (weaker : ∀ i, E i → F i) :
    Keeps config F s t :=
  fun i w read out held => kept i w read (fun h => out (weaker i h)) held

/-- A run starts an exit only after service, by a slashing or by an ejection. -/
private theorem keeps_run {x y : ForkedBeaconState preset} (run : Run config checks x y) :
    Keeps config (EjectedIn run) x.state y.state := by
  induction run with
  | nil => exact .refl _
  | @snoc m y pre step ih =>
    have first := ih.mono
      (F := EjectedIn (.snoc pre step))
      fun i ⟨a, b, ok, member, out⟩ => ⟨a, b, ok, .earlier member step, out⟩
    refine first.trans ?_
    cases step with
    | slot ok =>
      exact (keeps_slot ok).mono fun i out => ⟨_, _, ok, .last pre _, out⟩
    | block engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      exact keeps_processBlock blockRun.processedOk

private theorem keeps_genesisDeposit {leaves : Array DepositData}
    {entry : Deposit × Nat}
    (ok : genesisDeposit config checks leaves state entry = .ok after) :
    Keeps config E state after := by
  simp only [genesisDeposit, bind_ok_iff] at ok
  obtain ⟨root, _, deposited⟩ := ok
  exact (keeps_same (s := state) (t := { state with
    eth1Data := { state.eth1Data with depositRoot := root } })).trans
    (keeps_processDeposit deposited)

private theorem keeps_activateAtGenesis {index : Nat}
    (ok : activateAtGenesis state index = .ok after) : Keeps config E state after := by
  obtain ⟨v, _, found, -, -, set⟩ := activateAtGenesis_ok_iff.mp ok
  refine keeps_setValidatorAt (getValidatorAt_eq_ok_iff.mp found) (fun _ held => ?_) set
  split
  · refine held.imp id (.imp id fun served => ?_)
    have zero : GENESIS_EPOCH.toNat = 0 := rfl
    dsimp only
    omega
  · exact held

/-- At genesis every validator is served, as no exit is assigned. -/
private theorem genesis_served {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (i : Nat)
    (v : Validator) (read : g.state.validators.data[i]? = some v) : Served preset config v := by
  obtain ⟨hash, time, deposits, _, ok⟩ := genesis
  obtain ⟨_, _, deposited, activated, _, depositedOk, activatedOk, equal⟩ :=
    initializeBeaconStateFromEth1_ok ok
  have kept := (Keeps.fold (config := config) (E := fun _ => False)
    (fun _ _ _ ok => keeps_genesisDeposit ok) depositedOk).trans
    (Keeps.fold (fun _ _ _ ok => keeps_activateAtGenesis ok) activatedOk)
  rw [equal] at read
  exact kept i v read id fun u none => by simp [emptyGenesisState] at none

private theorem contains_split {x y a b : ForkedBeaconState preset} {run : Run config checks x y}
    {step : Step config checks a b} (member : run.Contains step) :
    ∃ (_ : Run config checks x a) (_ : Run config checks a y), True := by
  induction member with
  | last pre step => exact ⟨pre, .snoc .nil step, trivial⟩
  | earlier _ next ih =>
    obtain ⟨pre, post, -⟩ := ih
    exact ⟨pre, .snoc post next, trivial⟩

private theorem epoch_lt_far (s : BeaconState .mainnet fork) :
    (getCurrentEpoch s).toNat < 2 ^ 64 - 1 := by
  have bound := s.slot.toNat_lt
  have slots : Preset.mainnet.SLOTS_PER_EPOCH.toNat = 32 := by decide
  simp only [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div, slots]
  omega

/-- A validator with no activation at `x` activates only after the seed lookahead. -/
private theorem activates_later {x y : ForkedBeaconState preset} (run : Run config checks x y)
    {i : Nat} {v : Validator}
    (read : y.state.validators.data[i]? = some v)
    (waiting : ∀ u, x.state.validators.data[i]? = some u → u.activationEpoch = FAR_FUTURE_EPOCH)
    (open_ : v.activationEpoch < v.exitEpoch) :
    (getCurrentEpoch x.state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat <
      v.activationEpoch.toNat := by
  refine Nat.lt_of_not_le fun near => ?_
  have fixed : v.activationEpoch ≤ activityFixedEpoch x.state := by
    rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
    have := v.activationEpoch.toNat_lt
    omega
  have same := activeKept_of_chainSteps run.chainSteps _ fixed i
  have now : isActiveAt y.state v.activationEpoch i = true :=
    isActiveAt_eq_true_iff.mpr ⟨v, read, by simp [isActiveValidator, open_]⟩
  rw [now] at same
  obtain ⟨u, readU, active⟩ := isActiveAt_eq_true_iff.mp same.symm
  have start := activationLe_of_active active
  rw [waiting u readU] at start
  exact absurd (UInt64.lt_of_le_of_lt start open_) (UInt64.not_lt.mpr (le_farFuture _))

/-- A validator slashed on a run may not withdraw for the length of the slashings vector. -/
private theorem slashed_waits {g x y : ForkedBeaconState preset}
    -- The run starts from genesis.
    (genesis : Genesis config checks g)
    -- The chain reaches `x` from genesis.
    (before : Run config checks g x)
    -- The preset effective-balance caps are ordered.
    (caps : CapOrder preset)
    -- The minimum withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The chain continues from `x` to `y`.
    (run : Run config checks x y) {i : Nat}
    -- At `x`, the validator is not yet slashed.
    (clean : ∀ u, x.state.validators.data[i]? = some u → u.slashed = false) {v : Validator}
    -- At `y`, the validator is present.
    (read : y.state.validators.data[i]? = some v)
    -- At `y`, the validator is slashed.
    (marked : v.slashed = true) :
    -- Its withdrawable epoch lies at least one slashings vector after `x`.
    (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≤
      v.withdrawableEpoch.toNat := by
  induction run generalizing v with
  | nil =>
    rw [clean v read] at marked
    cases marked
  | @snoc m y pre step ih =>
    have one : Run config checks m y := .snoc .nil step
    cases found : m.state.validators.data[i]? with
    | none =>
      have outside := Array.getElem?_eq_none_iff.mp found
      exact absurd (step.new_validators_unassigned i v outside read).2
        ((Internal.CapStep.run one caps).1.appended delay i v outside read marked)
    | some u =>
      cases flag : u.slashed with
      | false =>
        have later := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
        have := (one.newly_slashed_withdrawableEpoch caps delay i u v found read flag marked).2
        omega
      | true =>
        have assigned := run_slashed_exit_assigned (before.append pre) genesis caps delay i u
          found flag
        rw [(one.slashed_withdrawable_eq caps i u v found read flag assigned).2]
        exact ih found flag

/-- A validator that may not withdraw at the end of a run could not withdraw on its way. -/
private theorem stays_back {g a y : ForkedBeaconState preset}
    -- The run starts from genesis.
    (genesis : Genesis config checks g)
    -- The chain reaches `a` from genesis.
    (before : Run config checks g a)
    -- The preset effective-balance caps are ordered.
    (caps : CapOrder preset)
    -- The minimum withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The chain continues from `a` to `y`.
    (run : Run config checks a y) {i : Nat} {u v : Validator}
    -- The validator is present at `a`.
    (readU : a.state.validators.data[i]? = some u)
    -- The validator is present at `y`.
    (read : y.state.validators.data[i]? = some v)
    -- The epoch at `a` is below the far-future sentinel.
    (finite : getCurrentEpoch a.state < FAR_FUTURE_EPOCH)
    -- The validator cannot withdraw at `y`.
    (stays : getCurrentEpoch y.state < v.withdrawableEpoch) :
    -- The validator could not withdraw at `a`.
    getCurrentEpoch a.state < u.withdrawableEpoch := by
  refine UInt64.not_le.mp fun open_ => ?_
  have later := currentEpoch_le_of_chainSteps run.chainSteps
  have same : v.withdrawableEpoch = u.withdrawableEpoch := by
    cases flag : u.slashed with
    | true =>
      exact (run.slashed_withdrawable_eq caps i u v readU read flag
        (run_slashed_exit_assigned before genesis caps delay i u readU flag)).2
    | false =>
      rcases before.withdrawable_eq_exit_delay genesis i u readU flag with ⟨-, far⟩ | sum
      · exact absurd (far ▸ open_) (UInt64.not_le.mpr finite)
      · refine (run.retired_validator caps i u v readU read ?_ flag open_).2.2
        rw [UInt64.le_iff_toNat_le] at open_ ⊢
        omega
  exact absurd (UInt64.le_trans (same ▸ open_) later) (UInt64.not_le.mpr stays)

/-- While a validator may not withdraw, no block of the run pays it below the floor. -/
private theorem run_floor {g x y : ForkedBeaconState .mainnet}
    -- The run starts from genesis.
    (genesis : Genesis config checks g)
    -- The chain reaches `x` from genesis.
    (before : Run config checks g x)
    -- The chain continues from `x` to `y`.
    (run : Run config checks x y)
    -- The minimum withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- From Gloas, the validator registry stays within the spec limit.
    (size : .glamsterdam ≤ y.fork → y.state.RegistryWithinLimit) {index : ValidatorIndex}
    -- The validator is present at `y`.
    {v : Validator} (found : y.state.validators.data[index.toNat]? = some v)
    -- The validator cannot withdraw at `y`.
    (stays : getCurrentEpoch y.state < v.withdrawableEpoch)
    {f : Base.Fork} {a b : BeaconState .mainnet f} {engine : ExecutionEngine .mainnet f}
    {signed : SignedBeaconBlock .mainnet f}
    -- No upgrade is due at `a`.
    {due : upgradeDue config ⟨f, a⟩ = false}
    -- Applying the signed block succeeds.
    {ok : applySignedBlock config checks engine a signed true = .ok b}
    -- The block step belongs to `run`.
    (member : run.Contains (.block engine signed due ok))
    -- The pre-operations run of the block.
    (input : StateBeforeOperationsRun config checks engine a signed.message) {balance : Gwei}
    -- The validator holds `balance` after the header step.
    (held : input.headed.balances.data[index.toNat]? = some balance) :
    -- The block's charged withdrawals leave at least the activation floor.
    Leaves index Preset.mainnet.MIN_ACTIVATION_BALANCE.toNat balance.toNat
      (Step.block (config := config) (checks := checks) engine signed due ok
        ).chargedWithdrawals.toArray := by
  obtain ⟨pre, post, -⟩ := contains_split member
  have full := before.append pre
  have within : a.RegistryWithinLimit := by
    by_cases late : .glamsterdam ≤ y.fork
    · exact Nat.le_trans (registryGrows_of_chainSteps post.chainSteps) (size late)
    · exact BeaconState.registryWithinLimit_of_lt
        (Nat.lt_of_le_of_lt (fork_le_of_chainSteps post.chainSteps) (Nat.lt_of_not_le late)) a
  have headedSize := (opensLater_headed input).2.1
  have matched : BalancesMatch input.headed := by
    have start := (full.invariant genesis.invariant).balancesMatch
    have parented : BalancesMatch input.parented := by
      by_cases gloas : .glamsterdam ≤ f
      · exact (frame_processParentExecutionPayload (input.parentedOk gloas)).balancesMatch start
      · rw [input.parentedBefore (Nat.lt_of_not_le gloas)]
        exact start
    obtain ⟨_, _, same⟩ := processBlockHeader_eq input.headedOk
    rw [same]
    exact parented
  have inside : index.toNat < a.validators.data.size := by
    have := (Array.getElem?_eq_some_iff.mp held).1
    unfold BalancesMatch at matched
    omega
  refine block_floor (by decide) (by decide) (by decide) within input inside held fun u read => ?_
  exact stays_back genesis full ⟨by decide, by decide⟩ delay post read found
    (UInt64.lt_iff_toNat_lt.mpr (epoch_lt_far a)) stays
end

section
open EthLib EthLib.Base EthLib.Consensus

/-- A slot of the run starts with the validator active, not exiting, and ejectable. -/
def EjectedInRun {preset : Preset} {config : Config} {checks : SignatureChecks}
    {a b : ForkedBeaconState preset} (run : Run config checks a b) (index : ValidatorIndex) :
    Prop :=
  ∃ (m n : ForkedBeaconState preset) (ok : advanceSlotAcross config checks m = .ok n),
    run.Contains (.slot ok) ∧ ∃ u, m.state.validators.data[index.toNat]? = some u ∧
      u.exitEpoch = FAR_FUTURE_EPOCH ∧
      isActiveValidator u (getCurrentEpoch m.state) = true ∧
      u.effectiveBalance ≤ config.EJECTION_BALANCE

/-- A validator's stake is locked while it cannot withdraw and no block pays it below 32 ETH. -/
def StakeLocked {config : Config} {checks : SignatureChecks}
    {x y : ForkedBeaconState .mainnet} (run : Run config checks x y)
    (index : ValidatorIndex) (v : Validator) : Prop :=
  -- The validator cannot withdraw at the final state.
  getCurrentEpoch y.state < v.withdrawableEpoch ∧
  -- Every block of the run that withdraws from the validator leaves at least 32 ETH.
  ∀ {f : Base.Fork} {a b : BeaconState .mainnet f} {engine : ExecutionEngine .mainnet f}
    {signed : SignedBeaconBlock .mainnet f}
    -- No upgrade is due at `a`.
    {due : upgradeDue config ⟨f, a⟩ = false}
    -- Applying the signed block succeeds.
    {ok : applySignedBlock config checks engine a signed true = .ok b},
    run.Contains (.block engine signed due ok) →
    ∀ (input : StateBeforeOperationsRun config checks engine a signed.message) {balance : Gwei},
      input.headed.balances.data[index.toNat]? = some balance →
      let paid := withdrawnFrom (Step.block (config := config) (checks := checks)
        engine signed due ok).chargedWithdrawals.toArray index
      paid = 0 ∨ paid + 32 * 10 ^ 9 ≤ balance.toNat

private theorem withdrawable_open_or_delayed {config : Config} {checks : SignatureChecks}
    {g y : ForkedBeaconState .mainnet}
    -- The run starts from genesis.
    (genesis : Genesis config checks g)
    -- The chain reaches `y` from genesis.
    (full : Run config checks g y)
    -- The minimum withdrawability delay is positive.
    (positive : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {index : ValidatorIndex} {v : Validator}
    -- The validator is present at `y`.
    (found : y.state.validators.data[index.toNat]? = some v) :
    -- Either withdrawability is still unassigned,
    v.withdrawableEpoch = FAR_FUTURE_EPOCH ∨
      -- or an exit is assigned and withdrawability is at least the delay later.
      (v.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
          v.withdrawableEpoch.toNat) := by
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have caps : CapOrder Preset.mainnet := ⟨by decide, by decide⟩
  by_cases open_ : v.exitEpoch = FAR_FUTURE_EPOCH
  · cases flag : v.slashed with
    | true =>
      exact absurd open_ (run_slashed_exit_assigned full genesis caps positive _ v found flag)
    | false =>
      rcases full.withdrawable_eq_exit_delay genesis _ v found flag with ⟨-, h⟩ | sum
      · exact .inl h
      · have := v.withdrawableEpoch.toNat_lt
        rw [open_, far] at sum
        omega
  · exact .inr ⟨open_, full.exit_withdrawable_delay genesis _ v found open_⟩

/-- An unactivated validator stays locked for the activation, exit, and withdrawability delays.

On mainnet this lock is 266 epochs if ejected and 522 epochs otherwise. -/
theorem Run.stakeLocked_of_unactivated {config : Config} {checks : SignatureChecks}
    {g x y : ForkedBeaconState .mainnet}
    -- The run starts from genesis.
    (genesis : Genesis config checks g)
    -- The chain reaches `x` from genesis.
    (before : Run config checks g x)
    -- The chain continues from `x` to `y`.
    (run : Run config checks x y)
    -- The minimum withdrawability delay is positive.
    (positive : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- From Gloas, the validator registry stays within the spec limit.
    (size : .glamsterdam ≤ y.fork → y.state.RegistryWithinLimit)
    -- The validator index at `y`.
    (index : ValidatorIndex) {v : Validator}
    -- The validator entry present at `y`.
    (found : y.state.validators.data[index.toNat]? = some v)
    -- At `x`, the validator has not yet been assigned an activation epoch.
    (waiting : ∀ u, x.state.validators.data[index.toNat]? = some u →
      u.activationEpoch = FAR_FUTURE_EPOCH)
    -- The final epoch lies within the short lock (or the long lock if not ejected in the run).
    (soon :
      (getCurrentEpoch y.state).toNat <
        (getCurrentEpoch x.state).toNat +
          (Preset.mainnet.MAX_SEED_LOOKAHEAD.toNat + 1 +
            (Preset.mainnet.MAX_SEED_LOOKAHEAD.toNat + 1) +
            config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) ∨
      ¬EjectedInRun run index ∧
        (getCurrentEpoch y.state).toNat <
          (getCurrentEpoch x.state).toNat +
            min (Preset.mainnet.MAX_SEED_LOOKAHEAD.toNat + 1 +
                  config.SHARD_COMMITTEE_PERIOD.toNat +
                  (Preset.mainnet.MAX_SEED_LOOKAHEAD.toNat + 1) +
                  config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
              Preset.mainnet.EPOCHS_PER_SLASHINGS_VECTOR.toNat) :
    -- The validator's stake stays locked through the run.
    StakeLocked run index v := by
  have full := before.append run
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have last := epoch_lt_far y.state
  have caps : CapOrder Preset.mainnet := ⟨by decide, by decide⟩
  have waits := withdrawable_open_or_delayed genesis full positive found
  have stays : (getCurrentEpoch y.state).toNat < v.withdrawableEpoch.toNat := by
    rcases waits with open_ | ⟨exited, delayed⟩
    · rw [open_, far]
      exact last
    have gap := full.exit_activation_gap genesis _ v found exited
    have activates := activates_later run found waiting (by
      rw [UInt64.lt_iff_toNat_lt]
      omega)
    rcases soon with soon | ⟨stays, soon⟩
    · omega
    have untouched : ∀ u, x.state.validators.data[index.toNat]? = some u →
        u.exitEpoch = FAR_FUTURE_EPOCH := fun u read => by
      refine Classical.byContradiction fun assigned => ?_
      have gap := before.exit_activation_gap genesis _ u read assigned
      have := u.exitEpoch.toNat_lt
      rw [waiting u read, far] at gap
      omega
    cases flag : v.slashed with
    | true =>
      have := slashed_waits genesis before caps positive run (fun u read => by
        by_contra marked
        exact run_slashed_exit_assigned before genesis caps positive _ u read
          (by simpa using marked) (untouched u read)) found flag
      omega
    | false =>
      rcases keeps_run run _ v found stays fun u read => .inl (untouched u read) with
        open_ | marked | served
      · exact absurd open_ exited
      · rw [flag] at marked
        cases marked
      · omega
  have staysU := UInt64.lt_iff_toNat_lt.mpr stays
  exact ⟨staysU, fun member input _ held =>
    run_floor genesis before run positive size found staysU member input held⟩

private theorem active_withdrawable_gt {config : Config} {checks : SignatureChecks}
    {g x y : ForkedBeaconState .mainnet}
    -- The run starts from genesis.
    (genesis : Genesis config checks g)
    -- The chain reaches `x` from genesis.
    (before : Run config checks g x)
    -- The chain continues from `x` to `y`.
    (run : Run config checks x y)
    -- The minimum withdrawability delay is positive.
    (positive : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {index : ValidatorIndex} {v : Validator}
    -- The validator is present at `y`.
    (found : y.state.validators.data[index.toNat]? = some v)
    -- The validator is active at `x`.
    (active : isActiveAt x.state (getCurrentEpoch x.state) index.toNat = true)
    -- The final epoch lies within the withdrawability delay from `x`.
    (soon : (getCurrentEpoch y.state).toNat ≤
      (getCurrentEpoch x.state).toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    -- The validator was already activated by `x`,
    v.activationEpoch ≤ getCurrentEpoch x.state ∧
      -- and cannot yet withdraw at `y`.
      getCurrentEpoch y.state < v.withdrawableEpoch := by
  have full := before.append run
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have last := epoch_lt_far y.state
  have waits := withdrawable_open_or_delayed genesis full positive found
  have same := activeKept_of_chainSteps run.chainSteps _
    (getCurrentEpoch_le_activityFixedEpoch x.state) index.toNat
  rw [active] at same
  obtain ⟨w, readW, now_⟩ := isActiveAt_eq_true_iff.mp same
  rw [found, Option.some.injEq] at readW
  subst readW
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at now_
  have exit := UInt64.lt_iff_toNat_lt.mp now_.2
  have stays : (getCurrentEpoch y.state).toNat < v.withdrawableEpoch.toNat := by
    rcases waits with open_ | ⟨-, delayed⟩
    · rw [open_, far]
      exact last
    · omega
  exact ⟨now_.1, UInt64.lt_iff_toNat_lt.mpr stays⟩

/-- An active validator stays locked for the minimum withdrawability delay. -/
theorem Run.stakeLocked_of_active {config : Config} {checks : SignatureChecks}
    {g x y : ForkedBeaconState .mainnet}
    -- The run starts from genesis.
    (genesis : Genesis config checks g)
    -- The chain reaches `x` from genesis.
    (before : Run config checks g x)
    -- The chain continues from `x` to `y`.
    (run : Run config checks x y)
    -- The minimum withdrawability delay is positive.
    (positive : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- From Gloas, the validator registry stays within the spec limit.
    (size : .glamsterdam ≤ y.fork → y.state.RegistryWithinLimit)
    -- The validator index at `y`.
    (index : ValidatorIndex) {v : Validator}
    -- The validator entry present at `y`.
    (found : y.state.validators.data[index.toNat]? = some v)
    -- The validator is active at `x`.
    (active : isActiveAt x.state (getCurrentEpoch x.state) index.toNat = true)
    -- The final epoch lies within the minimum withdrawability delay from `x`.
    (soon : (getCurrentEpoch y.state).toNat ≤
      (getCurrentEpoch x.state).toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    -- The validator's stake stays locked through the run.
    StakeLocked run index v := by
  have stays := (active_withdrawable_gt genesis before run positive found active soon).2
  exact ⟨stays, fun member input _ held =>
    run_floor genesis before run positive size found stays member input held⟩

/-- An active validator remains slashed or slashable for the minimum withdrawability delay. -/
theorem Run.slashed_or_slashable_of_active {config : Config} {checks : SignatureChecks}
    {g x y : ForkedBeaconState .mainnet}
    -- The run starts from genesis.
    (genesis : Genesis config checks g)
    -- The chain reaches `x` from genesis.
    (before : Run config checks g x)
    -- The chain continues from `x` to `y`.
    (run : Run config checks x y)
    -- The minimum withdrawability delay is positive.
    (positive : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The validator index at `y`.
    (index : ValidatorIndex) {v : Validator}
    -- The validator entry present at `y`.
    (found : y.state.validators.data[index.toNat]? = some v)
    -- The validator is active at `x`.
    (active : isActiveAt x.state (getCurrentEpoch x.state) index.toNat = true)
    -- The final epoch lies within the minimum withdrawability delay from `x`.
    (soon : (getCurrentEpoch y.state).toNat ≤
      (getCurrentEpoch x.state).toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    -- At `y`, the validator is either already slashed or still slashable.
    v.slashed = true ∨ isSlashableValidator v (getCurrentEpoch y.state) = true := by
  have ⟨actLe, stays⟩ := active_withdrawable_gt genesis before run positive found active soon
  have later := currentEpoch_le_of_chainSteps run.chainSteps
  cases flag : v.slashed with
  | true => exact .inl rfl
  | false =>
    refine .inr ?_
    simp only [isSlashableValidator, flag, Bool.not_false, Bool.true_and, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨UInt64.le_trans actLe later, stays⟩

/-- Every non-slashing, non-ejection exit occurs after the service period and seed lookahead. -/
theorem Run.exit_gt_activation_add_service_of_not_ejected {preset : Preset} {config : Config}
    {checks : SignatureChecks} {g y : ForkedBeaconState preset}
    -- The run starts from genesis.
    (genesis : Genesis config checks g)
    -- The chain reaches `y` from genesis.
    (run : Run config checks g y)
    -- The validator index at `y`.
    (index : ValidatorIndex) {v : Validator}
    -- The validator entry present at `y`.
    (found : y.state.validators.data[index.toNat]? = some v)
    -- No slot of the run could eject the validator.
    (notEjected : ¬EjectedInRun run index)
    -- The validator was not slashed.
    (unslashed : v.slashed = false)
    -- The validator has an assigned exit epoch.
    (exited : v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    -- The exit epoch lies strictly after activation plus service period and seed lookahead.
    v.activationEpoch.toNat + config.SHARD_COMMITTEE_PERIOD.toNat +
      preset.MAX_SEED_LOOKAHEAD.toNat < v.exitEpoch.toNat := by
  rcases keeps_run run _ v found notEjected (genesis_served genesis _) with
    open_ | marked | served
  · exact absurd open_ exited
  · rw [unslashed] at marked
    cases marked
  · exact served
end

end EthLib.Consensus

