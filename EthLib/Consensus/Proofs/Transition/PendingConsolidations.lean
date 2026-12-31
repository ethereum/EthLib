module

public import EthLib.Consensus.Proofs.Transition.Trace
public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
public import EthLib.Consensus.Proofs.Transition.Genesis
import EthLib.Consensus.Proofs.Transition.BalanceNotRaised
import EthLib.Consensus.Proofs.Transition.Committees
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.EpochPending

/-!
# Pending consolidation sources and lifecycle

Every pending source remains in the validator registry along a run.

Electra starts an empty queue, requests append existing indices, and processing drops a prefix.

With positive withdrawal delay, sources are distinct and keep their activation and exit ordering.

From PQ, this needs the unregistered withdrawal delay to be at least the minimum delay.

An assigned exit prevents a source from being queued twice, and slashing only delays withdrawal.

Before PQ the queue is in the order of its sources' exits, so no pending source can withdraw yet.
-/

@[expose] public section
namespace EthLib.Consensus
open Base
variable {preset : Preset} {config : Config} {checks : SignatureChecks}

def SamePendingQueue {f : Fork} (s t : BeaconState preset f) : Prop :=
  t.pendingConsolidations = s.pendingConsolidations

/-- A step keeps the pending consolidations and the earliest consolidation epoch.

Only a consolidation request, the pass of an epoch and the Electra upgrade write either. -/
private def QueueKept {f : Fork} (s t : BeaconState preset f) : Prop :=
  (t.pendingConsolidations, t.earliestConsolidationEpoch) =
    (s.pendingConsolidations, s.earliestConsolidationEpoch)

private theorem QueueKept.queue {f : Fork} {s t : BeaconState preset f} (kept : QueueKept s t) :
    SamePendingQueue s t :=
  congrArg Prod.fst kept

private theorem QueueKept.earliest {f : Fork} {s t : BeaconState preset f}
    (kept : QueueKept s t) : t.earliestConsolidationEpoch = s.earliestConsolidationEpoch :=
  congrArg Prod.snd kept

private theorem QueueKept.trans {f : Fork} {s t u : BeaconState preset f}
    (one : QueueKept s t) (two : QueueKept t u) : QueueKept s u :=
  Eq.trans two one

private theorem QueueKept.fold {f : Fork} {s t : BeaconState preset f} {α ε : Type}
    {step : BeaconState preset f → α → Except ε (BeaconState preset f)} {xs : List α}
    (kept : ∀ a item b, step a item = .ok b → QueueKept a b)
    (ok : xs.foldlM step s = .ok t) : QueueKept s t :=
  foldlM_ok_invariant (QueueKept s)
    (fun _ _ _ prior computed => prior.trans (kept _ _ _ computed)) rfl ok

private theorem QueueKept.setValidatorAt {f : Fork} {s t : BeaconState preset f}
    {i : Nat} {v : Validator} (ok : s.setValidatorAt i v = .ok t) : QueueKept s t := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok ok
  rfl

private theorem QueueKept.setValidator {f : Fork} {s t : BeaconState preset f}
    {i : ValidatorIndex} {v : Validator} (ok : s.setValidator i v = .ok t) :
    QueueKept s t :=
  setValidatorAt (by rwa [← setValidator_eq_setValidatorAt])

private theorem QueueKept.increase {f : Fork} {s t : BeaconState preset f}
    {i : ValidatorIndex} {amount : Gwei} (ok : increaseBalance s i amount = .ok t) :
    QueueKept s t := by
  obtain ⟨_, set⟩ := increaseBalance_ok ok
  obtain ⟨_, rfl⟩ := setBalance_ok set
  rfl

private theorem QueueKept.decrease {f : Fork} {s t : BeaconState preset f}
    {i : ValidatorIndex} {amount : Gwei} (ok : decreaseBalance s i amount = .ok t) :
    QueueKept s t := by
  obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp ok
  rfl

private theorem QueueKept.addValidator {f : Fork} {s t : BeaconState preset f}
    {pubkey : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    {extras : DepositExtras}
    (ok : addValidatorToRegistry s pubkey credentials amount extras = .ok t) : QueueKept s t := by
  obtain ⟨_, rfl⟩ := addValidatorToRegistry_ok ok
  rfl

/-- Starting an exit writes one validator and the exit queue only. -/
private theorem initiateValidatorExit_kept {f : Fork} {s t : BeaconState preset f}
    {index : ValidatorIndex} (ok : initiateValidatorExit config s index = .ok t) :
    t.balances = s.balances ∧ QueueKept s t := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok ok
  · exact ⟨rfl, rfl⟩
  · obtain ⟨_, _, rfl⟩ := exitEpochAndUpdateChurnAtFork_eq queue
    obtain ⟨_, rfl⟩ := setValidator_ok set
    exact ⟨rfl, rfl⟩

/-- Starting an exit writes one validator and the exit queue only.

So it keeps the balances and the pending consolidations. -/
theorem initiateValidatorExit_balances_eq_and_pendingConsolidations_eq {f : Fork}
    {s t : BeaconState preset f} {index : ValidatorIndex}
    (ok : initiateValidatorExit config s index = .ok t) :
    t.balances = s.balances ∧ t.pendingConsolidations = s.pendingConsolidations :=
  ⟨(initiateValidatorExit_kept ok).1, (initiateValidatorExit_kept ok).2.queue⟩

private theorem QueueKept.exit {f : Fork} {s t : BeaconState preset f}
    {i : ValidatorIndex} (ok : initiateValidatorExit config s i = .ok t) : QueueKept s t :=
  (initiateValidatorExit_kept ok).2

private theorem QueueKept.rewards {f : Fork} {s t : BeaconState preset f}
    (ok : processRewardsAndPenalties config s = .ok t) : QueueKept s t := by
  unfold QueueKept
  rw [processRewardsAndPenalties_frame ok]

private theorem QueueKept.slashings {f : Fork} {s t : BeaconState preset f}
    (ok : processSlashings s = .ok t) : QueueKept s t := by
  unfold QueueKept
  rw [processSlashings_frame ok]

private theorem QueueKept.compounding {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {index : ValidatorIndex}
    (ok : switchToCompoundingValidator s electra index = .ok t) : QueueKept s t := by
  obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps ok
  apply (setValidator run.switchedOk).trans
  obtain ⟨_, queued⟩ := queueExcessActiveBalance_writes run.queuedOk
  rw [SwitchToCompoundingValidatorRun.result, queued]
  rfl

theorem SamePendingQueue.compounding {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {index : ValidatorIndex}
    (ok : switchToCompoundingValidator s electra index = .ok t) : SamePendingQueue s t :=
  (QueueKept.compounding ok).queue

/-- An epoch stage keeps the pending consolidations, unless it is the stage that processes them. -/
theorem EpochStage.Edge.samePendingQueue {f : Fork} {stage : EpochStage}
    {s t : BeaconState preset f} (edge : EpochStage.Edge config checks stage s t)
    (other : stage ≠ .pendingConsolidations) : SamePendingQueue s t := by
  cases stage
  case rewards => exact (QueueKept.rewards edge).queue
  case slashings => exact (QueueKept.slashings edge).queue
  case pendingDeposits =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact processPendingDeposits_pendingConsolidations edge
    · exact edge ▸ rfl
  case pendingConsolidations => exact absurd rfl other
  case registry => exact (processRegistryUpdates_kept edge).2
  case effectiveBalances =>
    show t.pendingConsolidations = s.pendingConsolidations
    rw [processEffectiveBalanceUpdates_frame edge]
  all_goals exact (edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩).2.2.1

variable {fork : Fork} {state after : BeaconState preset fork}
  {engine : ExecutionEngine preset fork}

namespace QueueKept

private theorem slash {i : ValidatorIndex} {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config state i whistleblower = .ok after) :
    QueueKept state after := by
  obtain ⟨run, rfl⟩ := slashValidator_ok ok
  have first := (exit run.exitedOk).trans (setValidator run.markedOk)
  have second : QueueKept run.marked run.whistleblowerPaid :=
    (show QueueKept run.marked { run.marked with slashings := run.slashings } from rfl).trans
      ((decrease run.loweredOk).trans
        ((increase run.raisedOk).trans (increase run.whistleblowerPaidOk)))
  apply (first.trans second).trans
  rw [run.result_writes]
  rfl

private theorem proposer {slashing : ProposerSlashing _}
    (ok : processProposerSlashing config checks state slashing = .ok after) :
    QueueKept state after := by
  have slashed := slashValidator_of_processProposerSlashing ok
  exact slash slashed

private theorem slashIf {step next : BeaconState preset fork × Bool} {index : ValidatorIndex}
    (ok : slashIfSlashable config step index = .ok next) : QueueKept step.1 next.1 := by
  obtain ⟨state, slashedAny⟩ := step
  obtain ⟨run, rfl⟩ := slashIfSlashable_steps ok
  exact run.result_of slashedAny rfl fun _ _ slashed => slash slashed

private theorem attester {slashing : AttesterSlashing preset fork}
    (ok : processAttesterSlashing config checks state slashing = .ok after) :
    QueueKept state after := by
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing ok
  exact foldlM_ok_invariant (fun step : BeaconState preset fork × Bool =>
    QueueKept state step.1)
    (fun _ _ _ prior ok => prior.trans (slashIf ok))
    (show QueueKept state (state, false).1 from rfl) folded

private theorem voluntary {signed : SignedVoluntaryExit}
    (ok : processVoluntaryExit config checks state signed = .ok after) :
    QueueKept state after :=
  exit (processVoluntaryExit_initiates ok)

private theorem bls {signed : SignedBLSToExecutionChange}
    (ok : processBlsToExecutionChange config checks state signed = .ok after) :
    QueueKept state after := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
  have set := run.nextOk
  exact setValidator set

private theorem deposit {before : fork < .hegota} {deposit : Deposit}
    (electra : .pectra ≤ fork)
    (ok : processDeposit config checks before state deposit = .ok after) :
    QueueKept state after := by
  obtain ⟨_, _, next, _, applied⟩ := processDeposit_ok ok
  rcases applyDeposit_cases applied with rfl | ⟨_, _, _, rfl | ⟨-, added⟩, -, rfl⟩ | ⟨early, _⟩
  · rfl
  · rfl
  · exact (addValidator added :)
  · exact absurd electra (Nat.not_le_of_lt early)

private theorem depositRequest {electra : .pectra ≤ fork} {request : DepositRequest}
    (ok : processDepositRequest state electra request = .ok after) :
    QueueKept state after := by
  obtain ⟨_, rfl⟩ := processDepositRequest_ok ok
  rfl

/-- A partial withdrawal writes the exit churn and the pending partial withdrawals only. -/
private theorem partialWithdrawal {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {v : Validator} {amount owed : Gwei}
    (ok : requestPartialWithdrawal config state electra index v amount owed = .ok after) :
    QueueKept state after := by
  rcases requestPartialWithdrawal_steps ok with rfl | ⟨_, _, _, _, _, churned, -, -, rfl⟩
  · rfl
  · -- The result is a pair, so the equation is taken apart by its components.
    obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
    rfl

private theorem withdrawalRequest {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config state electra request = .ok after) :
    QueueKept state after := by
  rcases withdrawalRequest_cases ok with rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, withdrawn⟩
  · rfl
  · exact exit exited
  · exact partialWithdrawal withdrawn

private theorem voluntaryExitRequest {pq : .pq ≤ fork} {request : VoluntaryExitRequest}
    (ok : processVoluntaryExitRequest config state pq request = .ok after) :
    QueueKept state after := by
  rcases voluntaryExitRequest_cases ok with rfl | ⟨_, _, _, exited⟩
  · rfl
  · exact exit exited

private theorem attestation {attestation : Attestation preset fork} {parentSlot : Slot}
    (electra : .pectra ≤ fork)
    (ok : processAttestation config checks state parentSlot attestation = .ok after) :
    QueueKept state after := by
  rw [processAttestation_of_altair (show .altair ≤ fork from Nat.le_trans (by decide) electra)]
    at ok
  obtain ⟨run, rfl⟩ := processAttestationAltair_steps ok
  have last : QueueKept run.raised run.result := by
    rw [run.result_writes]
    rfl
  have flagged : ∀ (current : Bool) (participation : EpochParticipation preset fork),
      QueueKept state (setEpochParticipation state current participation) := by
    intro current participation
    rw [setEpochParticipation_eq]
    rfl
  exact (flagged _ _).trans ((increase run.raisedOk).trans last)

private theorem withdrawals {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (ok : processWithdrawals state capella payload = .ok after) :
    QueueKept state after :=
  processWithdrawals_of QueueKept rfl (fun _ applied => by
    apply applyExpectedWithdrawals_of_setters QueueKept (fun _ => rfl)
      (fun one two => one.trans two) (fun ok => by rw [applyWithdrawal_eq ok]; rfl)
      _ _ _ _ _ _ applied
    all_goals exact fun _ _ => rfl) ok

private theorem blockExecution {body : BeaconBlockBody preset fork} {bellatrix : .bellatrix ≤ fork}
    (ok : processBlockExecution config checks engine state body bellatrix = .ok after) :
    QueueKept state after :=
  processBlockExecution_of_writes QueueKept rfl (fun one two => one.trans two) withdrawals
    (fun _ _ => rfl) ok

/-- From Gloas, the payload of the parent is a step of a relation that each of its parts is. -/
private theorem parentPayload_of
    -- A relation between two states of the fork.
    (step : BeaconState preset fork → BeaconState preset fork → Prop)
    -- The relation is reflexive.
    (refl : ∀ s, step s s)
    -- The relation is transitive.
    (trans : ∀ {a b c}, step a b → step b c → step a c)
    -- It holds across a block frame that keeps the queue, its earliest epoch and the validators.
    (keep : ∀ {a b : BeaconState preset fork}, QueueKept a b → BlockFrame a b →
      b.validators = a.validators → step a b)
    -- It holds across a withdrawal request, from Electra on.
    (withdrawal : ∀ {a b} {electra : .pectra ≤ fork} {request : WithdrawalRequest},
      processWithdrawalRequest config a electra request = .ok b → step a b)
    -- It holds across a consolidation request, from Electra on.
    (consolidation : ∀ {a b} {electra : .pectra ≤ fork} {request : ConsolidationRequest},
      processConsolidationRequest config a electra request = .ok b → step a b)
    (voluntaryExit : ∀ {a b} {pq : .pq ≤ fork} {request : VoluntaryExitRequest},
      processVoluntaryExitRequest config a pq request = .ok b → step a b)
    -- The fork is Gloas or later, and a block body.
    {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork}
    -- The payload of the parent, with that body, takes `state` to `after`.
    (ok : processParentExecutionPayload config checks state gloas body = .ok after) :
    -- The relation holds from `state` to `after`.
    step state after := by
  rcases processParentExecutionPayload_ok ok with ⟨-, -, rfl⟩ |
    ⟨-, settledState, _, _, _, _, exited, validatorRegistrations, builderRegistrations, _, _,
      settledOk, depositsOk, withdrawalsOk, consolidationsOk, buildersOk, exitsOk, registeredOk,
      requestedOk, -, rfl⟩
  · exact refl _
  have folds {α : Type} {f : BeaconState preset fork → α → Except TransitionError _}
      (each : ∀ a x b, f a x = .ok b → step a b) {items : List α} {a b : BeaconState preset fork}
      (ok : items.foldlM f a = .ok b) : step a b :=
    (foldlM_ok_steps step refl trans each ok).1
  have settled := settleParentPayment_eq settledOk
  refine trans (keep (by rw [settled]; rfl) (frame_settleParentPayment settledOk)
      (by rw [settled])) <|
    trans (folds (fun _ _ _ ok => keep (depositRequest ok) (frame_processDepositRequest ok)
      (validators_processDepositRequest ok)) depositsOk) <|
    trans (folds (fun _ _ _ ok => withdrawal ok) withdrawalsOk) <|
    trans (folds (fun _ _ _ ok => consolidation ok) consolidationsOk) <|
    trans (folds (fun _ _ _ ok => by
      have frame := frame_processBuilderDepositRequest ok
      obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok
      exact keep rfl frame rfl) buildersOk) <|
    trans (folds (fun _ _ _ ok => by
      have frame := frame_processBuilderExitRequest ok
      obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok
      exact keep rfl frame rfl) exitsOk) <|
    trans (keep (a := exited) (b := { exited with
      validatorPqRegistrations := validatorRegistrations
      builderPqRegistrations := builderRegistrations }) rfl
      (BlockFrame.of_validators ⟨rfl, rfl⟩ (pqRegistrations := fun _ =>
        processParentPqRegistrations_distinct registeredOk))
      rfl) <|
    trans (processParentVoluntaryExits_rel step refl trans voluntaryExit requestedOk)
      (keep rfl (BlockFrame.of_validators ⟨rfl, rfl⟩) rfl)

end QueueKept

namespace SamePendingQueue

theorem refl (s : BeaconState preset fork) : SamePendingQueue s s := rfl

theorem proposer {slashing : ProposerSlashing _}
    (ok : processProposerSlashing config checks state slashing = .ok after) :
    SamePendingQueue state after :=
  (QueueKept.proposer ok).queue

theorem attester {slashing : AttesterSlashing preset fork}
    (ok : processAttesterSlashing config checks state slashing = .ok after) :
    SamePendingQueue state after :=
  (QueueKept.attester ok).queue

theorem voluntary {signed : SignedVoluntaryExit}
    (ok : processVoluntaryExit config checks state signed = .ok after) :
    SamePendingQueue state after :=
  (QueueKept.voluntary ok).queue

theorem bls {signed : SignedBLSToExecutionChange}
    (ok : processBlsToExecutionChange config checks state signed = .ok after) :
    SamePendingQueue state after :=
  (QueueKept.bls ok).queue

theorem deposit {before : fork < .hegota} {deposit : Deposit}
    (electra : .pectra ≤ fork)
    (ok : processDeposit config checks before state deposit = .ok after) :
    SamePendingQueue state after :=
  (QueueKept.deposit electra ok).queue

theorem depositRequest {electra : .pectra ≤ fork} {request : DepositRequest}
    (ok : processDepositRequest state electra request = .ok after) :
    SamePendingQueue state after :=
  (QueueKept.depositRequest ok).queue

theorem withdrawalRequest {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config state electra request = .ok after) :
    SamePendingQueue state after :=
  (QueueKept.withdrawalRequest ok).queue

theorem voluntaryExitRequest {pq : .pq ≤ fork} {request : VoluntaryExitRequest}
    (ok : processVoluntaryExitRequest config state pq request = .ok after) :
    SamePendingQueue state after :=
  (QueueKept.voluntaryExitRequest ok).queue

theorem attestation {attestation : Attestation preset fork} {parentSlot : Slot}
    (electra : .pectra ≤ fork)
    (ok : processAttestation config checks state parentSlot attestation = .ok after) :
    SamePendingQueue state after :=
  (QueueKept.attestation electra ok).queue

theorem blockExecution {body : BeaconBlockBody preset fork} {bellatrix : .bellatrix ≤ fork}
    (ok : processBlockExecution config checks engine state body bellatrix = .ok after) :
    SamePendingQueue state after :=
  (QueueKept.blockExecution ok).queue

end SamePendingQueue

/-- A property of the pending consolidation queue crosses an upgrade. -/
theorem upgradeNext_pending
    -- A property of a state of any fork, and the state before the upgrade.
    (P : ∀ {f : Fork}, BeaconState preset f → Prop)
    {pre : ForkedBeaconState preset}
    -- The property holds vacuously before Electra.
    (vacuous : ∀ {f : Fork} (s : BeaconState preset f), f < .pectra → P s)
    -- It holds on an Electra state with an empty queue, upgraded from a state before Electra.
    (empty : ∀ t : BeaconState preset .pectra, pre.fork < .pectra →
      (∀ electra, (t.pendingConsolidations electra).data.toList = []) → P t)
    -- From Electra on, it crosses a carry of the slot, registry, queue and earliest epoch.
    (carried : ∀ {f g : Fork} {s : BeaconState preset f} {t : BeaconState preset g}
      (electra : .pectra ≤ f) (later : .pectra ≤ g), f < .pq → g < .pq → t.slot = s.slot →
      t.validators.data = s.validators.data →
      (t.pendingConsolidations later).data = (s.pendingConsolidations electra).data →
      t.earliestConsolidationEpoch later = s.earliestConsolidationEpoch electra → P s → P t)
    (pq : ∀ {s : BeaconState preset .hegota} {t : BeaconState preset .pq},
      upgradeToPq config s = .ok t →
      t.validators.data.size = s.validators.data.size →
      (t.pendingConsolidations (by decide)).data = (s.pendingConsolidations (by decide)).data →
      P s → P t)
    -- The state after the upgrade, at a later fork.
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    -- The property holds before the upgrade.
    (holds : P pre.state)
    -- The upgrade takes `pre` to `post`.
    (ok : upgradeNext config checks pre = .ok post) :
    -- The property holds after the upgrade.
    P post.val.state := by
  -- After Electra, an upgrade carries the slot, registry, queue and earliest consolidation epoch.
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  · obtain ⟨_, _, rfl⟩ := ok
    exact vacuous _ (show Fork.altair < .pectra by decide)
  · subst ok; exact vacuous _ (show Fork.bellatrix < .pectra by decide)
  · subst ok; exact vacuous _ (show Fork.shapella < .pectra by decide)
  · subst ok; exact vacuous _ (show Fork.dencun < .pectra by decide)
  · obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [upgradeToElectra, bind_ok_iff] at upgraded
    obtain ⟨_, _, _, _, _, _, _, _, _, queued, compounded⟩ := upgraded
    have kept := QueueKept.fold (fun _ _ _ ok => by
      obtain ⟨_, _, _, rfl⟩ := queuePreActivation_writes ok
      rfl) queued
    have kept' := QueueKept.fold (fun _ _ _ ok => by
      rcases queueCompoundingExcess_cases ok with rfl | ⟨_, -, -, queueOk⟩
      · rfl
      · obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes queueOk
        rfl) compounded
    have queue := (kept.trans kept').queue
    apply empty _ (show Fork.dencun < .pectra by decide)
    intro electra
    unfold SamePendingQueue at queue
    rw [queue]
    simp [carryFields, show ¬ Fork.pectra ≤ .dencun from by decide]
  · obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [upgradeToFulu, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at upgraded
    obtain ⟨_, _, rfl⟩ := upgraded
    exact carried (s := state) (show Fork.pectra ≤ .pectra by decide)
      (show Fork.pectra ≤ .fusaka by decide)
      (show Fork.pectra < .pq by decide) (show Fork.fusaka < .pq by decide)
      rfl rfl rfl rfl holds
  · obtain ⟨_, upgraded, rfl⟩ := ok
    obtain ⟨_, _, _, _, rfl, -⟩ := upgradeToGloas_steps upgraded
    exact carried (s := state) (show Fork.pectra ≤ .fusaka by decide)
      (show Fork.pectra ≤ .glamsterdam by decide)
      (show Fork.fusaka < .pq by decide) (show Fork.glamsterdam < .pq by decide)
      rfl rfl rfl rfl holds
  · obtain ⟨_, upgraded, rfl⟩ := ok
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    exact carried (s := state) (show Fork.pectra ≤ .glamsterdam by decide)
      (show Fork.pectra ≤ .hegota by decide)
      (show Fork.glamsterdam < .pq by decide) (show Fork.hegota < .pq by decide)
      rfl rfl rfl rfl holds
  · obtain ⟨_, upgraded, rfl⟩ := ok
    refine pq upgraded (upgradeToPq_validators_size upgraded) ?_ holds
    obtain ⟨-, -, -, -, -, -, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp upgraded
    simp [upgradePqFields, carryList]

/-- Every pending consolidation names a source inside the registry. -/
def PendingSources {f : Fork} (s : BeaconState preset f) : Prop :=
  ∀ electra : .pectra ≤ f, ∀ entry ∈ (s.pendingConsolidations electra).data.toList,
    entry.sourceIndex.toNat < s.validators.data.size

/-- Each validator with an exit keeps its index, and its withdrawable epoch does not decrease.

A validator that is unslashed in the later state was unslashed before.

Its withdrawable epoch is then the same.

Only a slashing moves the withdrawable epoch of an exited validator, and it sets the flag. -/
def WithdrawalKept {f g : Fork} (s : BeaconState preset f)
    (t : BeaconState preset g) : Prop :=
  ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    v.exitEpoch ≠ FAR_FUTURE_EPOCH →
    ∃ w : Validator, t.validators.data[i]? = some w ∧ v.withdrawableEpoch ≤ w.withdrawableEpoch ∧
      (w.slashed = false → v.slashed = false ∧ w.withdrawableEpoch = v.withdrawableEpoch)

/-- Each validator with an assigned exit keeps exactly its withdrawable epoch. -/
private def WithdrawalExact {f g : Fork} (s : BeaconState preset f)
    (t : BeaconState preset g) : Prop :=
  ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    v.exitEpoch ≠ FAR_FUTURE_EPOCH →
    ∃ w : Validator, t.validators.data[i]? = some w ∧ w.withdrawableEpoch = v.withdrawableEpoch

/-- Each validator without an assigned exit keeps its withdrawable epoch.

Otherwise it gets one after `bound`. -/
private def WithdrawalUnassigned {f g : Fork} (bound : Nat) (s : BeaconState preset f)
    (t : BeaconState preset g) : Prop :=
  ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    v.exitEpoch = FAR_FUTURE_EPOCH →
    ∃ w : Validator, t.validators.data[i]? = some w ∧
      (w.withdrawableEpoch = v.withdrawableEpoch ∨ bound < w.withdrawableEpoch.toNat)

namespace WithdrawalKept

/-- A later state with the same validators keeps every withdrawable epoch. -/
theorem of_data {f g : Fork} {s : BeaconState preset f} {t : BeaconState preset g}
    (same : t.validators.data = s.validators.data := by rfl) : WithdrawalKept s t := by
  intro i v found _
  exact ⟨v, by rw [same]; exact found, UInt64.le_refl _, fun unslashed => ⟨unslashed, rfl⟩⟩

theorem trans {f g h : Fork} {s : BeaconState preset f} {t : BeaconState preset g}
    {u : BeaconState preset h} (one : WithdrawalKept s t) (two : WithdrawalKept t u)
    (life : RegistryLifecycle s t) : WithdrawalKept s u := by
  intro i v found assigned
  obtain ⟨w, middle, bound, exact⟩ := one i v found assigned
  obtain ⟨w', middle', kept⟩ := life.validators i v found
  have same : w' = w := Option.some.inj (middle'.symm.trans middle)
  subst w'
  obtain ⟨z, final, bound', exact'⟩ :=
    two i w middle (by rw [kept.exitEpoch assigned]; exact assigned)
  refine ⟨z, final, UInt64.le_trans bound bound', fun unslashed => ?_⟩
  obtain ⟨between, later⟩ := exact' unslashed
  obtain ⟨first, earlier⟩ := exact between
  exact ⟨first, later.trans earlier⟩

private theorem fold {α ε : Type}
    {step : BeaconState preset fork → α → Except ε (BeaconState preset fork)} {xs : List α}
    (kept : ∀ a item b, step a item = .ok b → WithdrawalKept a b)
    (life : ∀ a item b, step a item = .ok b → RegistryLifecycle a b)
    (ok : xs.foldlM step state = .ok after) : WithdrawalKept state after := by
  have both := foldlM_ok_invariant
    (fun s => WithdrawalKept state s ∧ RegistryLifecycle state s)
    (fun _ _ _ prior ok =>
      ⟨prior.1.trans (kept _ _ _ ok) prior.2, prior.2.trans (life _ _ _ ok)⟩)
    ⟨of_data, RegistryLifecycle.refl _⟩ ok
  exact both.1

/-- A write that keeps the withdrawable epoch and the slashed flag keeps the withdrawal. -/
private theorem kept_of_same {old v : Validator}
    (withdrawable : v.withdrawableEpoch = old.withdrawableEpoch) (flag : v.slashed = old.slashed)
    (_ : old.exitEpoch ≠ FAR_FUTURE_EPOCH) : old.withdrawableEpoch ≤ v.withdrawableEpoch ∧
      (v.slashed = false → old.slashed = false ∧ v.withdrawableEpoch = old.withdrawableEpoch) :=
  ⟨withdrawable ▸ UInt64.le_refl _, fun unslashed => ⟨flag ▸ unslashed, withdrawable⟩⟩

/-- A write at one position relates each old validator to the new one at its position.

The written validator is related to the old one by `kept`, and every other is kept. -/
private theorem setAt_transport (R : Validator → Validator → Prop) (refl : ∀ w, R w w)
    {i : Nat} {old v : Validator}
    (found : getValidatorAt state i = .ok old) (set : state.setValidatorAt i v = .ok after)
    (kept : R old v) :
    ∀ (j : Nat) (w : Validator), state.validators.data[j]? = some w →
      ∃ w', after.validators.data[j]? = some w' ∧ R w w' := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have oldEq : state.validators.data[i] = old := by simpa [getValidatorAt, inside] using found
  intro j w read
  by_cases same : j = i
  · subst j
    have eq : w = old := by simpa [Array.getElem?_eq_getElem inside, oldEq] using read.symm
    subst w
    refine ⟨v, ?_, kept⟩
    simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, inside]
  · refine ⟨w, ?_, refl w⟩
    simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, same, Ne.symm same] using read

private theorem setAt {i : Nat} {old v : Validator}
    (found : getValidatorAt state i = .ok old) (set : state.setValidatorAt i v = .ok after)
    (kept : old.exitEpoch ≠ FAR_FUTURE_EPOCH → old.withdrawableEpoch ≤ v.withdrawableEpoch ∧
      (v.slashed = false → old.slashed = false ∧ v.withdrawableEpoch = old.withdrawableEpoch)) :
    WithdrawalKept state after := fun j w read assigned => by
  obtain ⟨w', located, related⟩ := setAt_transport (fun a b => a.exitEpoch ≠ FAR_FUTURE_EPOCH →
      a.withdrawableEpoch ≤ b.withdrawableEpoch ∧
        (b.slashed = false → a.slashed = false ∧ b.withdrawableEpoch = a.withdrawableEpoch))
    (fun w => kept_of_same rfl rfl) found set kept j w read
  exact ⟨w', located, related assigned⟩

private theorem set {i : ValidatorIndex} {old v : Validator}
    (found : getValidator state i = .ok old) (written : state.setValidator i v = .ok after)
    (kept : old.exitEpoch ≠ FAR_FUTURE_EPOCH → old.withdrawableEpoch ≤ v.withdrawableEpoch ∧
      (v.slashed = false → old.slashed = false ∧ v.withdrawableEpoch = old.withdrawableEpoch)) :
    WithdrawalKept state after :=
  setAt (by rwa [← getValidator_eq_getValidatorAt])
    (by rwa [← setValidator_eq_setValidatorAt]) kept

/-- A later state with the same validators keeps every withdrawable epoch exactly. -/
private theorem exact_of_data {f g : Fork} {s : BeaconState preset f} {t : BeaconState preset g}
    (same : t.validators.data = s.validators.data := by rfl) : WithdrawalExact s t :=
  fun _ v found _ => ⟨v, by rw [same]; exact found, rfl⟩

private theorem exact_trans {f g h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset g} {u : BeaconState preset h} (one : WithdrawalExact s t)
    (two : WithdrawalExact t u) (life : RegistryLifecycle s t) : WithdrawalExact s u := by
  intro i v found assigned
  obtain ⟨w, middle, equal⟩ := one i v found assigned
  obtain ⟨w', middle', kept⟩ := life.validators i v found
  obtain rfl : w' = w := Option.some.inj (middle'.symm.trans middle)
  obtain ⟨z, final, equal'⟩ := two i w' middle (by rw [kept.exitEpoch assigned]; exact assigned)
  exact ⟨z, final, equal'.trans equal⟩

/-- A write that keeps the withdrawable epoch of an assigned exit keeps it exactly. -/
private theorem exact_setAt {i : Nat} {old v : Validator}
    (found : getValidatorAt state i = .ok old) (set : state.setValidatorAt i v = .ok after)
    (kept : old.exitEpoch ≠ FAR_FUTURE_EPOCH → v.withdrawableEpoch = old.withdrawableEpoch) :
    WithdrawalExact state after := fun j w read assigned => by
  obtain ⟨w', located, related⟩ := setAt_transport (fun a b => a.exitEpoch ≠ FAR_FUTURE_EPOCH →
      b.withdrawableEpoch = a.withdrawableEpoch) (fun _ _ => rfl) found set kept j w read
  exact ⟨w', located, related assigned⟩

/-- Starting an exit writes an exit epoch only to a validator that has none.

So it keeps every assigned exit's withdrawable epoch, exactly. -/
private theorem exit_exact {i : ValidatorIndex}
    (ok : initiateValidatorExit config state i = .ok after) :
    WithdrawalKept state after ∧ WithdrawalExact state after := by
  obtain ⟨v, found, ⟨_, rfl⟩ | ⟨far, queued, _, _, queue, _, written⟩⟩ :=
    initiateValidatorExit_ok ok
  · exact ⟨of_data, exact_of_data⟩
  · have same := (exitQueue_validators_removed queue).1
    have read : getValidatorAt queued i.toNat = .ok v := by
      rw [← getValidator_eq_getValidatorAt]
      exact (getValidator_of_validators_eq same i).trans found
    rw [setValidator_eq_setValidatorAt] at written
    have life : RegistryLifecycle state queued := .of_data (congrArg (·.data) same)
    exact ⟨(of_data (congrArg (·.data) same)).trans
        (setAt read written (fun assigned => False.elim (assigned far))) life,
      exact_trans (exact_of_data (congrArg (·.data) same))
        (exact_setAt read written (fun assigned => False.elim (assigned far))) life⟩

private theorem exit {i : ValidatorIndex}
    (ok : initiateValidatorExit config state i = .ok after) : WithdrawalKept state after :=
  (exit_exact ok).1

private theorem increase {i : ValidatorIndex} {amount : Gwei}
    (ok : increaseBalance state i amount = .ok after) : WithdrawalKept state after :=
  of_data (congrArg (·.data) (increaseBalance_validators ok))

private theorem slash {i : ValidatorIndex} {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config state i whistleblower = .ok after) :
    WithdrawalKept state after := by
  obtain ⟨run, done⟩ := slashValidator_ok ok
  have kept : after.validators = run.whistleblowerPaid.validators := by
    rw [done, run.validators_result]
  have same := kept.trans ((increaseBalance_validators run.whistleblowerPaidOk).trans
    ((increaseBalance_validators run.raisedOk).trans (decreaseBalance_validators run.loweredOk)))
  exact (exit run.exitedOk).trans
    ((set run.validatorOk run.markedOk (fun _ => ⟨by
      rw [UInt64.max_def]
      split
      · assumption
      · exact UInt64.le_refl _, fun unslashed => nomatch unslashed⟩)).trans
      (of_data (congrArg (·.data) same))
      (.setValidator run.validatorOk run.markedOk ⟨fun _ => rfl, fun _ => rfl⟩))
    (registryLifecycle_initiateValidatorExit run.exitedOk)

/-- Effective-balance updates write only effective balances. -/
private theorem effectiveUpdates
    (ok : processEffectiveBalanceUpdates state = .ok after) : WithdrawalKept state after := by
  -- The withdrawals compose only along a registry lifecycle, so the pass carries both.
  refine (processEffectiveBalanceUpdates_induction
    (fun s => WithdrawalKept state s ∧ RegistryLifecycle state s)
    (fun _ _ _ prior ok => ?_) ⟨of_data, RegistryLifecycle.refl _⟩ ok).1
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨_, found, _, _, _, _, set⟩ := ok
  have life : RegistryLifecycle _ _ := .setValidatorAt found set ⟨fun _ => rfl, fun _ => rfl⟩
  exact ⟨prior.1.trans (setAt found set (kept_of_same rfl rfl)) prior.2, prior.2.trans life⟩

/-- A switch to compounding credentials writes only the credentials and a balance. -/
private theorem compounding {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (ok : switchToCompoundingValidator state electra index = .ok after) :
    WithdrawalKept state after := by
  obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps ok
  exact (set run.validatorOk run.switchedOk (kept_of_same rfl rfl)).trans
    (of_data (congrArg (·.data) (queueExcessActiveBalance_validators run.queuedOk)))
    (.setValidator run.validatorOk run.switchedOk ⟨fun _ => rfl, fun _ => rfl⟩)

/-- A later state with the same validators keeps every unassigned withdrawable epoch. -/
private theorem unassigned_of_data {f g : Fork} {bound : Nat} {s : BeaconState preset f}
    {t : BeaconState preset g} (same : t.validators.data = s.validators.data := by rfl) :
    WithdrawalUnassigned bound s t :=
  fun _ v found _ => ⟨v, by rw [same]; exact found, .inl rfl⟩

/-- An unassigned exit stays so or gets an exact one, so the two relations compose. -/
private theorem unassigned_trans {f g h : Fork} {bound : Nat} {s : BeaconState preset f}
    {t : BeaconState preset g} {u : BeaconState preset h}
    (one : WithdrawalUnassigned bound s t) (exact : WithdrawalExact t u)
    (two : WithdrawalUnassigned bound t u) : WithdrawalUnassigned bound s u := by
  intro i v found far
  obtain ⟨w, middle, first⟩ := one i v found far
  by_cases still : w.exitEpoch = FAR_FUTURE_EPOCH
  · obtain ⟨z, final, second⟩ := two i w middle still
    refine ⟨z, final, ?_⟩
    rcases second with same | late
    · rw [same]
      exact first
    · exact .inr late
  · obtain ⟨z, final, same⟩ := exact i w middle still
    exact ⟨z, final, by rw [same]; exact first⟩

/-- Take a write that keeps an unassigned exit's withdrawable epoch, or sets it after `bound`.

It relates every validator so. -/
private theorem unassigned_setAt {bound : Nat} {i : Nat} {old v : Validator}
    (found : getValidatorAt state i = .ok old) (set : state.setValidatorAt i v = .ok after)
    (kept : old.exitEpoch = FAR_FUTURE_EPOCH →
      v.withdrawableEpoch = old.withdrawableEpoch ∨ bound < v.withdrawableEpoch.toNat) :
    WithdrawalUnassigned bound state after := fun j w read far => by
  obtain ⟨w', located, related⟩ := setAt_transport (fun a b => a.exitEpoch = FAR_FUTURE_EPOCH →
      b.withdrawableEpoch = a.withdrawableEpoch ∨ bound < b.withdrawableEpoch.toNat)
    (fun _ _ => .inl rfl) found set kept j w read
  exact ⟨w', located, related far⟩

/-- Starting an exit sets the withdrawable epoch after the current epoch and both delays.

The exit queue gives an exit after the seed lookahead, and the withdrawal delay adds to it. -/
private theorem unassigned_exit {i : ValidatorIndex}
    (ok : initiateValidatorExit config state i = .ok after) :
    WithdrawalUnassigned ((getCurrentEpoch state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) state after := by
  obtain ⟨v, found, ⟨_, rfl⟩ | ⟨_, queued, exitEpoch, withdrawable, queue, summed, written⟩⟩ :=
    initiateValidatorExit_ok ok
  · exact unassigned_of_data
  · have same := (exitQueue_validators_removed queue).1
    have read : getValidatorAt queued i.toNat = .ok v := by
      rw [← getValidator_eq_getValidatorAt]
      exact (getValidator_of_validators_eq same i).trans found
    rw [setValidator_eq_setValidatorAt] at written
    have late : (getCurrentEpoch state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat +
        config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < withdrawable.toNat := by
      have after := exitQueue_lt_removed queue
      have sum := (Uint64.addChecked_ok_iff.mp summed).2
      omega
    intro j w read' far
    have moved : queued.validators.data[j]? = some w := by rw [same]; exact read'
    obtain ⟨w', located, related⟩ := setAt_transport (fun a b =>
        a.exitEpoch = FAR_FUTURE_EPOCH →
          b.withdrawableEpoch = a.withdrawableEpoch ∨
            (getCurrentEpoch state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat +
              config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < b.withdrawableEpoch.toNat)
      (fun _ _ => .inl rfl) read written (fun _ => .inr late) j w moved
    exact ⟨w', located, related far⟩

/-- From Electra, registry updates write eligibility, activation and new exits only.

So they keep every assigned exit's withdrawable epoch exactly.

They give each newly assigned exit a withdrawable epoch past the seed lookahead and the delay. -/
private theorem registry_unassigned (electra : .pectra ≤ fork)
    (ok : processRegistryUpdates config state = .ok after) :
    WithdrawalKept state after ∧ WithdrawalExact state after ∧
      WithdrawalUnassigned ((getCurrentEpoch state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat +
        config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) state after := by
  have all := processRegistryUpdates_invariant_of_electra electra
    (fun s => WithdrawalKept state s ∧ WithdrawalExact state s ∧ RegistryLifecycle state s ∧
      WithdrawalUnassigned ((getCurrentEpoch state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat +
        config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) state s ∧ s.slot = state.slot)
    (fun _ _ a _ b prior ok => by
      have life : RegistryLifecycle a b := by
        obtain ⟨_, found, ⟨-, _, -, written⟩ | ⟨-, -, _, -, exited⟩ | ⟨-, -, eligible, written⟩ |
            ⟨-, -, -, rfl⟩⟩ := updateRegistryEntryElectra_steps ok
        · exact .setValidatorAt found written ⟨fun _ => rfl, fun _ => rfl⟩
        · exact registryLifecycle_initiateValidatorExit exited
        · exact .setValidatorAt found written
            ⟨fun h => False.elim (h (activationEpoch_of_isEligibleForActivation eligible)),
              fun _ => rfl⟩
        · exact .refl _
      have step : WithdrawalKept a b ∧ WithdrawalExact a b ∧
          WithdrawalUnassigned ((getCurrentEpoch a).toNat + preset.MAX_SEED_LOOKAHEAD.toNat +
            config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) a b := by
        obtain ⟨_, found, ⟨-, _, -, written⟩ | ⟨-, -, _, -, exited⟩ | ⟨-, -, -, written⟩ |
            ⟨-, -, -, rfl⟩⟩ := updateRegistryEntryElectra_steps ok
        · exact ⟨setAt found written (kept_of_same rfl rfl), exact_setAt found written fun _ => rfl,
            unassigned_setAt found written fun _ => .inl rfl⟩
        · exact ⟨(exit_exact exited).1, (exit_exact exited).2, unassigned_exit exited⟩
        · exact ⟨setAt found written (kept_of_same rfl rfl), exact_setAt found written fun _ => rfl,
            unassigned_setAt found written fun _ => .inl rfl⟩
        · exact ⟨of_data, exact_of_data, unassigned_of_data⟩
      have slot : b.slot = a.slot := (frame_updateRegistryEntryElectra ok).slot
      have epoch : getCurrentEpoch a = getCurrentEpoch state := by
        simp only [getCurrentEpoch, prior.2.2.2.2]
      exact ⟨prior.1.trans step.1 prior.2.2.1, exact_trans prior.2.1 step.2.1 prior.2.2.1,
        prior.2.2.1.trans life,
        unassigned_trans prior.2.2.2.1 step.2.1 (by rw [← epoch]; exact step.2.2),
        slot.trans prior.2.2.2.2⟩)
    ⟨of_data, exact_of_data, RegistryLifecycle.refl _, unassigned_of_data, rfl⟩ ok
  exact ⟨all.1, all.2.1, all.2.2.2.1⟩

/-- From Electra, registry updates write eligibility, activation and new exits only.

So they also keep every assigned exit's withdrawable epoch exactly. -/
private theorem registry_exact (electra : .pectra ≤ fork)
    (ok : processRegistryUpdates config state = .ok after) :
    WithdrawalKept state after ∧ WithdrawalExact state after :=
  ⟨(registry_unassigned electra ok).1, (registry_unassigned electra ok).2.1⟩

/-- From Electra, registry updates write eligibility, activation and new exits only. -/
private theorem registry (electra : .pectra ≤ fork)
    (ok : processRegistryUpdates config state = .ok after) : WithdrawalKept state after :=
  (registry_exact electra ok).1

private theorem append {v : Validator}
    (added : after.validators.data = state.validators.data.push v) :
    WithdrawalKept state after := by
  intro i old found _
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  refine ⟨old, ?_, UInt64.le_refl _, fun unslashed => ⟨unslashed, rfl⟩⟩
  simpa [added, Array.getElem?_push, Nat.ne_of_lt inside] using found

private theorem deposit {deposit : PendingDeposit}
    (ok : applyPendingDeposit config checks state deposit = .ok after) :
    WithdrawalKept state after := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, ok⟩ | ⟨_, ok⟩
  · exact of_data
  · exact increase ok
  · exact append (addValidatorToRegistry_validators_eq_push ok)

/-- Pending deposits raise balances or append validators. -/
private theorem pendingDeposits {electra : .pectra ≤ fork}
    (ok : processPendingDeposits config checks state electra = .ok after) :
    WithdrawalKept state after := by
  obtain ⟨run, rfl⟩ := processPendingDeposits_applied ok
  exact (fold (fun _ _ _ => deposit) (fun _ _ _ => registryLifecycle_applyPendingDeposit)
    run.applies :)

/-- A proposer slashing moves the withdrawable epoch only of the validator it slashes. -/
private theorem proposer {slashing : ProposerSlashing _}
    (ok : processProposerSlashing config checks state slashing = .ok after) :
    WithdrawalKept state after := by
  have slashed := slashValidator_of_processProposerSlashing ok
  exact slash slashed

/-- An attester slashing moves the withdrawable epochs only of the validators it slashes. -/
private theorem attester {slashing : AttesterSlashing preset fork}
    (ok : processAttesterSlashing config checks state slashing = .ok after) :
    WithdrawalKept state after := by
  have one {a b : BeaconState preset fork × Bool} {i : ValidatorIndex}
      (ok : slashIfSlashable config a i = .ok b) : WithdrawalKept a.1 b.1 := by
    obtain ⟨s, flag⟩ := a
    obtain ⟨run, rfl⟩ := slashIfSlashable_steps ok
    exact run.result_of flag of_data fun _ _ slashed => slash slashed
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing ok
  have both := foldlM_ok_invariant
    (fun s : BeaconState preset fork × Bool =>
      WithdrawalKept state s.1 ∧ RegistryLifecycle state s.1)
    (fun _ _ _ prior ok => ⟨prior.1.trans (one ok) prior.2,
      prior.2.trans (registryLifecycle_slashIfSlashable ok)⟩)
    (show WithdrawalKept state (state, false).1 ∧ RegistryLifecycle state (state, false).1 from
      ⟨of_data, .refl _⟩) folded
  exact both.1

/-- A change to execution credentials writes only the credentials. -/
private theorem bls {signed : SignedBLSToExecutionChange}
    (ok : processBlsToExecutionChange config checks state signed = .ok after) :
    WithdrawalKept state after := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
  have found := run.validatorOk
  have written := run.nextOk
  exact set found written (kept_of_same rfl rfl)

/-- An attestation keeps the validators. -/
private theorem attestation {attestation : Attestation preset fork} {parentSlot : Slot}
    (ok : processAttestation config checks state parentSlot attestation = .ok after) :
    WithdrawalKept state after :=
  of_data (congrArg (·.data) (processAttestation_registry ok).1)

/-- From Electra, a block deposit keeps every validator or appends one. -/
private theorem blockDeposit {before : fork < .hegota} {deposit : Deposit}
    (electra : .pectra ≤ fork)
    (ok : processDeposit config checks before state deposit = .ok after) :
    WithdrawalKept state after := by
  obtain ⟨_, _, next, _, applied⟩ := processDeposit_ok ok
  rcases applyDeposit_cases applied with rfl | ⟨_, _, _, rfl | ⟨-, added⟩, -, rfl⟩ | ⟨early, _⟩
  · exact of_data
  · exact of_data
  · have data := addValidatorToRegistry_validators_eq_push added
    exact append data
  · exact absurd electra (Nat.not_le_of_lt early)

/-- A deposit request appends a pending deposit only. -/
private theorem depositRequest {electra : .pectra ≤ fork} {request : DepositRequest}
    (ok : processDepositRequest state electra request = .ok after) :
    WithdrawalKept state after := by
  obtain ⟨_, rfl⟩ := processDepositRequest_ok ok
  exact of_data

/-- A withdrawal request starts an exit or queues a partial withdrawal. -/
private theorem withdrawalRequest {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config state electra request = .ok after) :
    WithdrawalKept state after := by
  rcases withdrawalRequest_cases ok with rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, withdrawn⟩
  · exact of_data
  · exact exit exited
  · exact of_data (congrArg (·.data) (requestPartialWithdrawal_kept withdrawn).1)

private theorem voluntaryExitRequest {pq : .pq ≤ fork} {request : VoluntaryExitRequest}
    (ok : processVoluntaryExitRequest config state pq request = .ok after) :
    WithdrawalKept state after := by
  rcases voluntaryExitRequest_cases ok with rfl | ⟨_, _, _, exited⟩
  · exact of_data
  · exact exit exited

/-- The execution part of a block keeps the validators, so it keeps their withdrawal epochs. -/
private theorem blockExecution {body : BeaconBlockBody preset fork} {bellatrix : .bellatrix ≤ fork}
    (ok : processBlockExecution config checks engine state body bellatrix = .ok after) :
    WithdrawalKept state after :=
  of_data (congrArg (·.data) (processBlockExecution_validators ok))

/-- Queueing for activation writes only the eligibility epoch. -/
private theorem queued_fields {validator queued : Validator}
    (ok : queueForActivation state validator = .ok queued) :
    queued.activationEpoch = validator.activationEpoch ∧ queued.exitEpoch = validator.exitEpoch ∧
      queued.withdrawableEpoch = validator.withdrawableEpoch := by
  obtain ⟨_, rfl, -⟩ := queueForActivation_ok ok
  exact ⟨rfl, rfl, rfl⟩

/-- Before Electra, registry updates keep every assigned exit's withdrawable epoch exactly. -/
private theorem registry_exact_early (before : fork < .pectra)
    (ok : processRegistryUpdates config state = .ok after) : WithdrawalExact state after := by
  obtain ⟨updated, _, updatedOk, _, activated⟩ :=
    processRegistryUpdates_ok_of_lt_electra before ok
  -- The first pass queues each entry, then may start its exit.
  have first := foldlM_ok_invariant
    (fun s => WithdrawalExact state s ∧ RegistryLifecycle state s)
    (fun a _ b prior step => by
      simp only [updateRegistryEntry, bind_ok_iff, liftAccessor_ok] at step
      obtain ⟨v, found, queued, queuedOk, marked, markedOk, step⟩ := step
      obtain ⟨activation, exit, withdrawable⟩ := queued_fields queuedOk
      have exact₁ : WithdrawalExact a marked := exact_setAt found markedOk fun _ => withdrawable
      have life₁ : RegistryLifecycle a marked :=
        .setValidatorAt found markedOk ⟨fun _ => activation, fun _ => exit⟩
      have both : WithdrawalExact a b ∧ RegistryLifecycle a b := by
        split at step
        · simp only [bind_ok_iff, liftAccessor_ok] at step
          obtain ⟨_, _, exited⟩ := step
          exact ⟨exact_trans exact₁ (exit_exact exited).2 life₁,
            life₁.trans (registryLifecycle_initiateValidatorExit exited)⟩
        · simp only [pure, Except.pure, Except.ok.injEq] at step
          exact step ▸ ⟨exact₁, life₁⟩
      exact ⟨exact_trans prior.1 both.1 prior.2, prior.2.trans both.2⟩)
    ⟨exact_of_data, RegistryLifecycle.refl _⟩ updatedOk
  -- Each activation writes only an activation epoch.
  have second := foldlM_ok_invariant
    (fun s : BeaconState preset fork => ∀ (i : Nat) (v : Validator),
      updated.validators.data[i]? = some v →
        ∃ w : Validator, s.validators.data[i]? = some w ∧
          w.withdrawableEpoch = v.withdrawableEpoch)
    (fun a _ b prior step => by
      simp only [activateValidator, bind_ok_iff, liftAccessor_ok] at step
      obtain ⟨v, found, _, _, set⟩ := step
      rw [setValidator_eq_setValidatorAt] at set
      rw [getValidator_eq_getValidatorAt] at found
      intro i u read
      obtain ⟨w, middle, same⟩ := prior i u read
      obtain ⟨z, final, same'⟩ := setAt_transport
        (fun x y => y.withdrawableEpoch = x.withdrawableEpoch) (fun _ => rfl) found set rfl
        i w middle
      exact ⟨z, final, same'.trans same⟩)
    (fun _ v read => ⟨v, read, rfl⟩) activated
  intro i v found assigned
  obtain ⟨w, middle, same⟩ := first.1 i v found assigned
  obtain ⟨z, final, same'⟩ := second i w middle
  exact ⟨z, final, same'.trans same⟩

end WithdrawalKept

/-- A queued consolidation assigns its source an exit epoch and pushes one entry on the queue. -/
theorem queueConsolidation_queued
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    -- The withdrawal delay is positive, which the exit epoch needs to be assigned.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- Queueing the consolidation from the source to the target succeeds with the state `after`.
    (ok : queueConsolidation config state electra sourceIndex source targetIndex = .ok after) :
    -- The step goes through states `churned` and `written`, with epochs `epoch` and `withdrawal`.
    ∃ (churned written : BeaconState preset fork) (epoch withdrawal : Epoch),
      -- The exit epoch comes from the consolidation churn.
      computeConsolidationEpochAndUpdateChurn config state electra source.effectiveBalance =
        .ok (churned, epoch) ∧
      -- That exit epoch is not the far future.
      epoch ≠ FAR_FUTURE_EPOCH ∧
      -- That exit epoch is after the current epoch.
      getCurrentEpoch state < epoch ∧
      -- The withdrawal epoch is the exit epoch plus the withdrawal delay, and fits in 64 bits.
      withdrawal.toNat = epoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ∧
      -- The source is written over the state the churn returns.
      churned.setValidator sourceIndex
        { source with exitEpoch := epoch, withdrawableEpoch := withdrawal } = .ok written ∧
      -- The new state keeps the validators of the written state.
      after.validators = written.validators ∧
      -- The queue of consolidations gains one entry, from the source to the target, at its end.
      (after.pendingConsolidations electra).data.toList =
        (state.pendingConsolidations electra).data.toList ++
          [{ sourceIndex := sourceIndex, targetIndex := targetIndex }] := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps ok
  have churnOk := run.churned
  have queueEq := (QueueKept.setValidator run.writtenOk).queue
  change run.written.pendingConsolidations = state.pendingConsolidations at queueEq
  have sum := (Uint64.addChecked_ok_iff.mp run.withdrawalOk).2
  -- The churn places the exit no earlier than the first epoch an exit may take.
  have later : getCurrentEpoch state < run.churn.epoch := by
    apply UInt64.lt_iff_toNat_lt.mpr
    have early := (computeConsolidationEpochAndUpdateChurn_first churnOk).1
    omega
  refine ⟨_, run.written, run.churn.epoch, run.withdrawal, churnOk, fun eq => ?_, later, sum,
    run.writtenOk, rfl, ?_⟩
  · have bound := run.withdrawal.toNat_lt
    rw [eq] at sum
    have farNat : FAR_FUTURE_EPOCH.toNat = 18446744073709551615 := rfl
    rw [farNat] at sum
    omega
  · show run.pending.data.toList = _
    rw [appendWithinLimit_data run.pendingOk, queueEq, Array.toList_push]

/-- A later state keeps each withdrawable epoch, or sets it after the current epoch of `s`. -/
private def WithdrawableLate {f g : Fork} (s : BeaconState preset f)
    (t : BeaconState preset g) : Prop :=
  ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    ∃ w : Validator, t.validators.data[i]? = some w ∧
      (w.withdrawableEpoch = v.withdrawableEpoch ∨ getCurrentEpoch s < w.withdrawableEpoch)

namespace WithdrawableLate

private theorem of_data {f g : Fork} {s : BeaconState preset f} {t : BeaconState preset g}
    (same : t.validators.data = s.validators.data) : WithdrawableLate s t :=
  fun _ v found => ⟨v, by rw [same]; exact found, .inl rfl⟩

private theorem trans {s t u : BeaconState preset fork} (one : WithdrawableLate s t)
    (two : WithdrawableLate t u) (slot : t.slot = s.slot) : WithdrawableLate s u := by
  intro i v found
  obtain ⟨w, middle, first⟩ := one i v found
  obtain ⟨z, last, second⟩ := two i w middle
  refine ⟨z, last, ?_⟩
  rcases second with same | late
  · rw [same]
    exact first
  · have epoch : getCurrentEpoch t = getCurrentEpoch s := by
      unfold getCurrentEpoch
      rw [slot]
    exact .inr (epoch ▸ late)

/-- A write that keeps the withdrawable epoch, or sets it after the current epoch, keeps it so. -/
private theorem setAt {s t : BeaconState preset fork} {epoch : Epoch} {i : Nat} {old v : Validator}
    (found : getValidatorAt s i = .ok old) (set : s.setValidatorAt i v = .ok t)
    (kept : v.withdrawableEpoch = old.withdrawableEpoch ∨ epoch < v.withdrawableEpoch) :
    ∀ (j : Nat) (w : Validator), s.validators.data[j]? = some w →
      ∃ z : Validator, t.validators.data[j]? = some z ∧
        (z.withdrawableEpoch = w.withdrawableEpoch ∨ epoch < z.withdrawableEpoch) := by
  exact WithdrawalKept.setAt_transport
    (fun a b => b.withdrawableEpoch = a.withdrawableEpoch ∨ epoch < b.withdrawableEpoch)
    (fun _ => .inl rfl) found set kept

/-- Starting an exit sets the withdrawable epoch after the current epoch. -/
private theorem exit {s t : BeaconState preset fork} {i : ValidatorIndex}
    (ok : initiateValidatorExit config s i = .ok t) : WithdrawableLate s t := by
  obtain ⟨v, found, ⟨_, rfl⟩ | ⟨_, queued, exitEpoch, withdrawable, queue, summed, written⟩⟩ :=
    initiateValidatorExit_ok ok
  · exact of_data rfl
  · have same := (exitEpochAndUpdateChurnAtFork_validators queue).1
    have read : getValidatorAt queued i.toNat = .ok v := by
      rw [← getValidator_eq_getValidatorAt]
      exact (getValidator_of_validators_eq same i).trans found
    rw [setValidator_eq_setValidatorAt] at written
    have late : getCurrentEpoch s < withdrawable := by
      apply UInt64.lt_iff_toNat_lt.mpr
      have after := exitEpochAndUpdateChurnAtFork_lt queue
      rw [getCurrentEpoch_removeValidatorPqRegistration] at after
      have sum := (Uint64.addChecked_ok_iff.mp summed).2
      omega
    intro j w found'
    exact setAt read written (.inr late) j w (by rw [same]; exact found')

/-- A withdrawal request keeps each withdrawable epoch, or sets it after the current epoch. -/
private theorem withdrawalRequest {s t : BeaconState preset fork} {electra : .pectra ≤ fork}
    {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config s electra request = .ok t) : WithdrawableLate s t := by
  rcases withdrawalRequest_cases ok with rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, withdrawn⟩
  · exact of_data rfl
  · exact exit exited
  · exact of_data (congrArg (·.data) (requestPartialWithdrawal_kept withdrawn).1)

/-- A consolidation request keeps each withdrawable epoch, or sets it after the current epoch.

A switch to compounding credentials keeps them all; a queued source gets one after its exit. -/
private theorem consolidationRequest {s t : BeaconState preset fork} {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (ok : processConsolidationRequest config s electra request = .ok t) :
    WithdrawableLate s t := by
  rcases consolidationRequest_cases ok with rfl | ⟨index, _, _, switched⟩ |
    ⟨sourceIndex, source, _, _, accepted, queued⟩
  · exact of_data rfl
  · obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps switched
    have read : getValidatorAt s index.toNat = .ok run.validator := by
      rw [← getValidator_eq_getValidatorAt]
      exact run.validatorOk
    have switchedAt := run.switchedOk
    rw [setValidator_eq_setValidatorAt] at switchedAt
    intro j w found
    obtain ⟨z, located, kept⟩ := setAt (epoch := getCurrentEpoch s) read switchedAt (.inl rfl) j w
      found
    exact ⟨z, by rw [queueExcessActiveBalance_validators run.queuedOk]; exact located, kept⟩
  · obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
    have churnOk := run.churned
    have sum := (Uint64.addChecked_ok_iff.mp run.withdrawalOk).2
    have later : getCurrentEpoch s < run.withdrawal := by
      apply UInt64.lt_iff_toNat_lt.mpr
      have early := (computeConsolidationEpochAndUpdateChurn_first churnOk).1
      omega
    have written := run.writtenOk
    rw [setValidator_eq_setValidatorAt] at written
    have read : getValidatorAt run.churn.result.1 sourceIndex.toNat = .ok source := by
      rw [← getValidator_eq_getValidatorAt]
      exact getValidator_eq_ok_iff.mpr accepted.sourceAt
    intro j w found
    exact setAt read written (.inr later) j w found

/-- From PQ, a voluntary exit request keeps each withdrawable epoch, or sets it after this epoch.
-/
private theorem voluntaryExitRequest {s t : BeaconState preset fork} {pq : .pq ≤ fork}
    {request : VoluntaryExitRequest}
    (ok : processVoluntaryExitRequest config s pq request = .ok t) : WithdrawableLate s t := by
  rcases voluntaryExitRequest_cases ok with rfl | ⟨_, _, -, exited⟩
  · exact of_data rfl
  · exact exit exited

end WithdrawableLate

/-- From Gloas, the parent payload keeps each withdrawable epoch or sets one after this epoch.

An exit or a queued consolidation sets it so. -/
theorem processParentExecutionPayload_withdrawableLate {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (ok : processParentExecutionPayload config checks state gloas body = .ok after) :
    ∀ (i : Nat) (v : Validator), state.validators.data[i]? = some v →
      ∃ w : Validator, after.validators.data[i]? = some w ∧
        (w.withdrawableEpoch = v.withdrawableEpoch ∨ getCurrentEpoch state < w.withdrawableEpoch) :=
  (processParentExecutionPayload_step_of (fun a b => WithdrawableLate a b ∧ b.slot = a.slot)
    (fun _ => ⟨WithdrawableLate.of_data rfl, rfl⟩)
    (fun one two => ⟨one.1.trans two.1 one.2, two.2.trans one.2⟩)
    (fun frame same => ⟨.of_data (congrArg (·.data) same), frame.slot⟩)
    (fun ok => ⟨.withdrawalRequest ok, (frame_processWithdrawalRequest ok).slot⟩)
    (fun ok => ⟨.consolidationRequest ok, (frame_processConsolidationRequest ok).slot⟩)
    (fun ok => ⟨.voluntaryExitRequest ok, (frame_processVoluntaryExitRequest ok).slot⟩) ok).1

/-- The steps of an epoch keep the earliest consolidation epoch.

Only a consolidation request writes it, and no epoch stage makes one. -/
private theorem earliestLaws : EpochFrameLaws (preset := preset) (fork := fork)
    fun s t => t.earliestConsolidationEpoch = s.earliestConsolidationEpoch where
  refl _ := rfl
  trans one two := two.trans one
  setValidatorAt set _ _ _ _ _ := (QueueKept.setValidatorAt set).earliest
  increaseBalance ok := (QueueKept.increase ok).earliest
  decreaseBalance ok := (QueueKept.decrease ok).earliest
  initiateValidatorExit ok := (QueueKept.exit ok).earliest
  addValidatorToRegistry ok _ := (QueueKept.addValidator ok).earliest
  eth1DataVotes _ _ := rfl
  inactivityScores _ _ := rfl
  slashings _ _ := rfl
  randaoMixes _ _ := rfl
  historicalRoots _ _ := rfl
  historicalSummaries _ _ := rfl
  participationRecords _ := rfl
  pendingConsolidations _ _ := rfl
  syncCommittees _ _ _ := rfl
  proposerLookahead _ _ := rfl
  ptcWindow _ _ := rfl
  aggregationWindow _ _ := rfl
  pendingDeposits _ _ _ := rfl

/-- Every epoch stage keeps the earliest consolidation epoch.

The laws above cover all stages but four, which keep it by their shape. -/
private theorem EpochStage.Edge.consolidationEarliest {stage : EpochStage}
    {s t : BeaconState preset fork} (edge : EpochStage.Edge config checks stage s t) :
    t.earliestConsolidationEpoch = s.earliestConsolidationEpoch := by
  cases stage
  case justification =>
    obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok edge
    · rfl
    · have rest := weighJustificationAndFinalization_frame weighed
      rw [← rest]
  case payments =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · rw [processBuilderPendingPayments_eq edge]
    · exact edge ▸ rfl
  case participation =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · subst edge
      rfl
    · exact earliestLaws.processParticipationRecordUpdates edge
  case pendingDeposits =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact earliestLaws.processPendingDeposits edge
    · exact edge ▸ rfl
  all_goals
    exact earliestLaws.epochEdge (by exact ⟨nofun, nofun, nofun, nofun⟩)
      (EpochStage.action_cases.mpr edge)

/-- From Electra, an epoch stage other than the pending consolidations is a frame of the queue.

It keeps the queue and the earliest consolidation epoch, every withdrawal and the slot. -/
private theorem EpochStage.Edge.withdrawalFrame {stage : EpochStage}
    {s t : BeaconState preset fork} (electra : .pectra ≤ fork)
    (edge : EpochStage.Edge config checks stage s t) (other : stage ≠ .pendingConsolidations) :
    QueueKept s t ∧ RegistryLifecycle s t ∧ WithdrawalKept s t ∧ t.slot = s.slot := by
  have queue : QueueKept s t := by
    have same : t.pendingConsolidations = s.pendingConsolidations := edge.samePendingQueue other
    unfold QueueKept
    rw [same, edge.consolidationEarliest]
  cases stage
  case registry =>
    exact ⟨queue, registryLifecycle_processRegistryUpdates edge,
      WithdrawalKept.registry electra edge, (frame_processRegistryUpdates edge).slot⟩
  case pendingDeposits =>
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
    exact ⟨queue, registryLifecycle_processPendingDeposits edge,
      WithdrawalKept.pendingDeposits edge, (frame_processPendingDeposits edge).slot⟩
  case pendingConsolidations => exact absurd rfl other
  case effectiveBalances =>
    exact ⟨queue, registryLifecycle_processEffectiveBalanceUpdates edge,
      WithdrawalKept.effectiveUpdates edge, (frame_processEffectiveBalanceUpdates edge).slot⟩
  case rewards =>
    have same := congrArg (·.data) (edge.validators_eq ⟨nofun, nofun, nofun⟩)
    exact ⟨queue, .of_data same, .of_data same, (frame_processRewardsAndPenalties edge).slot⟩
  case slashings =>
    have same := congrArg (·.data) (edge.validators_eq ⟨nofun, nofun, nofun⟩)
    exact ⟨queue, .of_data same, .of_data same, (frame_processSlashings edge).slot⟩
  all_goals
    have kept := edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
    have same := congrArg (·.data) kept.1
    exact ⟨queue, .of_data same, .of_data same, kept.2.2.2.2⟩

/-- Distinct pending sources have activated and keep their assigned exit and withdrawal delay. -/
def PendingConsolidationInvariant (config : Config) {fork : Fork}
    (s : BeaconState preset fork) : Prop :=
  ∀ electra : .pectra ≤ fork,
    ((s.pendingConsolidations electra).data.toList.map (·.sourceIndex)).Nodup ∧
    ∀ c ∈ (s.pendingConsolidations electra).data.toList,
      ∃ v : Validator, s.validators.data[c.sourceIndex.toNat]? = some v ∧
        v.activationEpoch ≤ getCurrentEpoch s ∧
        v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
          v.withdrawableEpoch.toNat ∧ v.exitEpoch ≠ FAR_FUTURE_EPOCH

namespace PendingConsolidationInvariant

private theorem kept {s t : BeaconState preset fork}
    (holds : PendingConsolidationInvariant config s) (queue : SamePendingQueue s t)
    (life : RegistryLifecycle s t) (withdrawal : WithdrawalKept s t)
    (epoch : getCurrentEpoch s ≤ getCurrentEpoch t) :
    PendingConsolidationInvariant config t := by
  intro electra
  obtain ⟨unique, sources⟩ := holds electra
  unfold SamePendingQueue at queue
  rw [queue]
  refine ⟨unique, fun c mem => ?_⟩
  obtain ⟨v, found, active, ordered, assigned⟩ := sources c mem
  obtain ⟨w, read, later⟩ := life.validators c.sourceIndex.toNat v found
  obtain ⟨w', read', bound, -⟩ := withdrawal c.sourceIndex.toNat v found assigned
  have eq : w' = w := Option.some.inj (read'.symm.trans read)
  subst w'
  refine ⟨w, read, ?_, ?_, ?_⟩
  · by_cases activation : v.activationEpoch = FAR_FUTURE_EPOCH
    · have bound := w.activationEpoch.toNat_lt
      have active' := UInt64.le_trans active epoch
      simp only [UInt64.le_iff_toNat_le, activation, FAR_FUTURE_EPOCH] at active' ⊢
      have farNat : (UInt64.ofNat (2 ^ 64 - 1)).toNat = 18446744073709551615 := rfl
      rw [farNat] at active'
      omega
    · rw [later.activationEpoch activation]
      exact UInt64.le_trans active epoch
  · rw [later.exitEpoch assigned]
    exact Nat.le_trans ordered (UInt64.le_iff_toNat_le.mp bound)
  · rw [later.exitEpoch assigned]; exact assigned

theorem pendingDeposits (holds : PendingConsolidationInvariant config state)
    {electra : .pectra ≤ fork}
    (ok : processPendingDeposits config checks state electra = .ok after) :
    PendingConsolidationInvariant config after := by
  apply holds.kept (processPendingDeposits_pendingConsolidations ok)
    (registryLifecycle_processPendingDeposits ok) (WithdrawalKept.pendingDeposits ok)
  rw [show getCurrentEpoch after = getCurrentEpoch state from
    congrArg (computeEpochAtSlot preset) (frame_processPendingDeposits ok).slot]
  exact UInt64.le_refl _

private theorem consolidations (holds : PendingConsolidationInvariant config state)
    {electra : .pectra ≤ fork}
    (ok : processPendingConsolidations state electra = .ok after) :
    PendingConsolidationInvariant config after := by
  intro witness
  obtain ⟨unique, sources⟩ := holds witness
  obtain ⟨result, _, _, queue⟩ := processPendingConsolidations_pass ok
  have registry := (processPendingConsolidations_kept ok).1
  have epoch : getCurrentEpoch after = getCurrentEpoch state :=
    congrArg (computeEpochAtSlot preset) (frame_processPendingConsolidations ok).slot
  rw [queue, registry, epoch]
  refine ⟨?_, fun c mem => sources c (List.mem_of_mem_drop mem)⟩
  exact unique.sublist ((List.drop_sublist _ _).map _)

private theorem framed (holds : PendingConsolidationInvariant config state)
    (queue : SamePendingQueue state after) (life : RegistryLifecycle state after)
    (withdrawal : WithdrawalKept state after) (slot : after.slot = state.slot) :
    PendingConsolidationInvariant config after := by
  apply holds.kept queue life withdrawal
  rw [show getCurrentEpoch after = getCurrentEpoch state from
    congrArg (computeEpochAtSlot preset) slot]
  exact UInt64.le_refl _

/-- Every epoch stage keeps the invariant.

Pending consolidations have their own lemma above.

Every other stage keeps the queue, the slot and each withdrawal of a validator with an exit. -/
theorem _root_.EthLib.Consensus.EpochStage.Edge.pendingConsolidationInvariant
    {stage : EpochStage} {s t : BeaconState preset fork}
    (edge : EpochStage.Edge config checks stage s t)
    (holds : PendingConsolidationInvariant config s) : PendingConsolidationInvariant config t := by
  by_cases electra : .pectra ≤ fork
  case neg => exact fun witness => absurd witness electra
  by_cases pass : stage = .pendingConsolidations
  · subst pass
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
    exact holds.consolidations edge
  · obtain ⟨queue, life, withdrawal, slot⟩ := edge.withdrawalFrame electra pass
    exact holds.framed queue.queue life withdrawal slot

end PendingConsolidationInvariant

/-- From Electra, each unslashed pending source withdraws no later than the sources behind it.

All pending sources withdraw after the epoch `bound`.

It adds three facts about each source to the invariant of the pending consolidations.

- If it is unslashed, it withdraws no later than each source behind it in the queue.
- If it is unslashed, it withdraws by the earliest consolidation epoch plus the minimum delay.
- It can withdraw only after the epoch `bound`.

These facts read withdrawable epochs only, not exit epochs.

The upgrade to PQ lowers the exit of each unregistered source, so an order of exits can break.

It lowers the withdrawable epoch of an unslashed one at most to the fork epoch plus a delay.

The delay is the one for unregistered validators. -/
def PendingConsolidationsOrdered (config : Config) (bound : Nat) {fork : Fork}
    (s : BeaconState preset fork) : Prop :=
  PendingConsolidationInvariant config s ∧ ∀ electra : .pectra ≤ fork,
    -- An unslashed source withdraws no later than each source behind it in the queue.
    (s.pendingConsolidations electra).data.toList.Pairwise (fun a b => ∀ v w,
      s.validators.data[a.sourceIndex.toNat]? = some v →
        s.validators.data[b.sourceIndex.toNat]? = some w → v.slashed = false →
          v.withdrawableEpoch ≤ w.withdrawableEpoch) ∧
    ∀ c ∈ (s.pendingConsolidations electra).data.toList, ∀ v,
      s.validators.data[c.sourceIndex.toNat]? = some v →
        -- If it is unslashed, it withdraws by the earliest consolidation epoch plus the delay.
        (v.slashed = false → v.withdrawableEpoch.toNat ≤
          (s.earliestConsolidationEpoch electra).toNat +
            config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) ∧
        -- It can withdraw only after the epoch `bound`.
        bound < v.withdrawableEpoch.toNat

/-- Each pending consolidation names two different validators of the registry. -/
def PendingApart {f : Fork} (s : BeaconState preset f) : Prop :=
  ∀ electra : .pectra ≤ f, ∀ c ∈ (s.pendingConsolidations electra).data.toList,
    c.sourceIndex ≠ c.targetIndex ∧ c.sourceIndex.toNat < s.validators.data.size ∧
      c.targetIndex.toNat < s.validators.data.size

/-- The pending consolidations are ordered at the current epoch.

Each names two different validators, and its target is in the registry.

A slot and the upgrades keep it, and so does a block when the withdrawal delay is positive. -/
def PendingConsolidationsSound (config : Config) {f : Fork} (s : BeaconState preset f) : Prop :=
  PendingConsolidationsOrdered config (getCurrentEpoch s).toNat s ∧ PendingApart s

/-- A step that keeps the queue keeps it apart, and the registry only grows. -/
private theorem PendingApart.kept {f : Fork} {s t : BeaconState preset f}
    (queue : QueueKept s t) (life : RegistryLifecycle s t) (holds : PendingApart s) :
    PendingApart t := by
  intro electra c member
  have same : t.pendingConsolidations = s.pendingConsolidations := queue.queue
  rw [same] at member
  obtain ⟨apart, source, target⟩ := holds electra c member
  exact ⟨apart, Nat.lt_of_lt_of_le source life.size_le, Nat.lt_of_lt_of_le target life.size_le⟩

/-- The pass of an epoch keeps a suffix of the queue and the registry, so it keeps it apart. -/
private theorem PendingApart.consolidations {electra : .pectra ≤ fork}
    (holds : PendingApart state) (ok : processPendingConsolidations state electra = .ok after) :
    PendingApart after := by
  intro witness c member
  obtain ⟨_, passed, -, queue⟩ := processPendingConsolidations_pass ok
  rw [queue, passPendingConsolidations_drop passed] at member
  have kept := holds witness c ((List.dropWhile_suffix _).subset member)
  rw [(processPendingConsolidations_kept ok).1]
  exact kept

/-- Two different pubkeys found in the registry are at two different indices. -/
private theorem consolidationRequest_indices_ne {state : BeaconState preset fork}
    {p q : Cryptography.Bls.BLSPubkey} {i j : UInt64} (differ : p ≠ q)
    (foundA : (findValidatorByPubkey state p).map (·.val) = some i.toNat)
    (foundB : (findValidatorByPubkey state q).map (·.val) = some j.toNat) :
    i ≠ j := by
  intro same
  subst same
  obtain ⟨a, foundA, indexA⟩ := Option.map_eq_some_iff.mp foundA
  obtain ⟨b, foundB, indexB⟩ := Option.map_eq_some_iff.mp foundB
  obtain rfl : a = b := Fin.ext (indexA.trans indexB.symm)
  unfold findValidatorByPubkey at foundA foundB
  have keyA := (Array.findFinIdx?_eq_some_iff.mp foundA).1
  have keyB := (Array.findFinIdx?_eq_some_iff.mp foundB).1
  simp only [beq_iff_eq] at keyA keyB
  exact differ (keyA.symm.trans keyB)

namespace PendingConsolidationsOrdered

variable {bound : Nat}

private theorem mono {lower : Nat} (holds : PendingConsolidationsOrdered config bound state)
    (le : lower ≤ bound) : PendingConsolidationsOrdered config lower state :=
  ⟨holds.1, fun electra => ⟨(holds.2 electra).1, fun c mem v found =>
    have ⟨exact, late⟩ := (holds.2 electra).2 c mem v found
    ⟨exact, Nat.lt_of_le_of_lt le late⟩⟩⟩

/-- A step keeps the order when it keeps the queue, the earliest epoch and every withdrawal. -/
private theorem kept {s t : BeaconState preset fork}
    (holds : PendingConsolidationsOrdered config bound s) (queue : QueueKept s t)
    (life : RegistryLifecycle s t) (withdrawal : WithdrawalKept s t)
    (epoch : getCurrentEpoch s ≤ getCurrentEpoch t) :
    PendingConsolidationsOrdered config bound t := by
  refine ⟨holds.1.kept queue.queue life withdrawal epoch, fun electra => ?_⟩
  obtain ⟨sorted, sources⟩ := holds.2 electra
  -- A queued source moves its withdrawal only if it is slashed.
  have later : ∀ c ∈ (s.pendingConsolidations electra).data.toList, ∀ w,
      t.validators.data[c.sourceIndex.toNat]? = some w → ∃ v,
        s.validators.data[c.sourceIndex.toNat]? = some v ∧
        v.withdrawableEpoch ≤ w.withdrawableEpoch ∧
        (w.slashed = false → v.slashed = false ∧ w.withdrawableEpoch = v.withdrawableEpoch) := by
    intro c mem w now
    obtain ⟨v, found, -, -, far⟩ := (holds.1 electra).2 c mem
    obtain ⟨_, read', grown, same⟩ := withdrawal _ v found far
    obtain rfl := Option.some.inj (read'.symm.trans now)
    exact ⟨v, found, grown, same⟩
  have sameQueue : t.pendingConsolidations = s.pendingConsolidations := queue.queue
  rw [sameQueue]
  refine ⟨sorted.imp_of_mem fun memA memB order v' w' readA readB unslashed => ?_,
    fun c mem w now => ?_⟩
  · obtain ⟨v, foundA, -, sameA⟩ := later _ memA v' readA
    obtain ⟨w, foundB, grownB, -⟩ := later _ memB w' readB
    obtain ⟨before, equal⟩ := sameA unslashed
    rw [equal]
    exact UInt64.le_trans (order v w foundA foundB before) grownB
  · obtain ⟨v, found, grown, same⟩ := later c mem w now
    obtain ⟨exact, late⟩ := sources c mem v found
    have grownNat := UInt64.le_iff_toNat_le.mp grown
    refine ⟨fun unslashed => ?_, by omega⟩
    obtain ⟨before, equal⟩ := same unslashed
    rw [equal, queue.earliest]
    exact exact before

/-- A step at one slot keeps the order at the current epoch, under the conditions of `kept`. -/
private theorem framed
    (holds : PendingConsolidationsOrdered config (getCurrentEpoch state).toNat state)
    (queue : QueueKept state after) (life : RegistryLifecycle state after)
    (withdrawal : WithdrawalKept state after) (slot : after.slot = state.slot) :
    PendingConsolidationsOrdered config (getCurrentEpoch after).toNat after := by
  have epoch : getCurrentEpoch after = getCurrentEpoch state :=
    congrArg (computeEpochAtSlot preset) slot
  rw [epoch]
  exact holds.kept queue life withdrawal (by rw [epoch]; exact UInt64.le_refl _)

/-- The pass of an epoch leaves only sources that withdraw after the next epoch.

It stops at an unslashed source that cannot withdraw in the next epoch.

Each later source withdraws no earlier, since the source it stops at is unslashed. -/
private theorem consolidations {electra : .pectra ≤ fork}
    (holds : PendingConsolidationsOrdered config bound state)
    (ok : processPendingConsolidations state electra = .ok after) :
    PendingConsolidationsOrdered config (max bound (getCurrentEpoch state + 1).toNat) after := by
  refine ⟨holds.1.consolidations ok, fun witness => ?_⟩
  obtain ⟨sorted, sources⟩ := holds.2 witness
  obtain ⟨result, passed, -, queue⟩ := processPendingConsolidations_pass ok
  have earliest : after.earliestConsolidationEpoch = state.earliestConsolidationEpoch :=
    earliestLaws.processPendingConsolidations ok
  rw [queue, passPendingConsolidations_drop passed, (processPendingConsolidations_kept ok).1,
    earliest]
  let stops := fun consolidation : PendingConsolidation =>
    state.validators.data[consolidation.sourceIndex.toNat]?.any fun source =>
      source.slashed || source.withdrawableEpoch ≤ getCurrentEpoch state + 1
  have suffix := List.dropWhile_suffix (l := (state.pendingConsolidations witness).data.toList)
    stops
  refine ⟨sorted.sublist suffix.sublist, fun c mem v found => ?_⟩
  have inQueue := suffix.subset mem
  obtain ⟨exact, late⟩ := sources c inQueue v found
  refine ⟨exact, Nat.max_lt.mpr ⟨late, ?_⟩⟩
  -- The first source left is unslashed and withdraws after the next epoch.
  obtain ⟨head, tail, split⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem mem)
  have stopped := List.head?_dropWhile_not stops (state.pendingConsolidations witness).data.toList
  rw [split] at stopped
  simp only [List.head?_cons] at stopped
  have headQueued := suffix.subset (split ▸ List.mem_cons_self)
  obtain ⟨u, foundHead, -, -, -⟩ := (holds.1 witness).2 head headQueued
  simp only [stops, foundHead, Option.any_some, Bool.or_eq_false_iff, decide_eq_false_iff_not,
    UInt64.not_le] at stopped
  have waits := UInt64.lt_iff_toNat_lt.mp stopped.2
  -- A later source withdraws no earlier than the first one, which is unslashed.
  have ordered := sorted.sublist suffix.sublist
  rw [split, List.pairwise_cons] at ordered
  rw [split] at mem
  rcases List.mem_cons.mp mem with rfl | inTail
  · obtain rfl := Option.some.inj (found.symm.trans foundHead)
    exact waits
  · have order := UInt64.le_iff_toNat_le.mp (ordered.1 c inTail u v foundHead found stopped.1)
    omega

/-- A consolidation request appends its source, which exits at the new earliest epoch. -/
private theorem queue
    -- From Electra, a source and a target validator index, and the source validator.
    {electra : .pectra ≤ fork} {sourceIndex targetIndex : ValidatorIndex}
    {source : Validator}
    -- The queue is ordered at the current epoch of `state`.
    (holds : PendingConsolidationInvariant config state)
    -- The source index reads `source` in the registry.
    (found : state.validators.data[sourceIndex.toNat]? = some source)
    -- The activation epoch of the source is at or before the current epoch.
    (active : source.activationEpoch ≤ getCurrentEpoch state)
    -- The source has no exit epoch yet.
    (far : source.exitEpoch = FAR_FUTURE_EPOCH)
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- Queueing the consolidation takes `state` to `after`.
    (ok : queueConsolidation config state electra sourceIndex source targetIndex = .ok after) :
    PendingConsolidationInvariant config after ∧
      (PendingConsolidationsOrdered config (getCurrentEpoch state).toNat state →
        -- The queue stays ordered at the current epoch of `after`.
        PendingConsolidationsOrdered config (getCurrentEpoch after).toNat after) := by
  -- The new exit is no earlier than any queued exit, and the source withdraws after this epoch.
  have frame := frame_queueConsolidation found ok
  have sameEpoch : getCurrentEpoch after = getCurrentEpoch state :=
    congrArg (computeEpochAtSlot preset) frame.slot
  obtain ⟨run, rfl⟩ := queueConsolidation_steps ok
  have churnOk := run.churned
  have data := appendWithinLimit_data run.pendingOk
  obtain ⟨churnEarliest, churnRegistry, -⟩ :=
    computeConsolidationEpochAndUpdateChurn_earliest churnOk
  -- The churn call opens no earlier than the queue, and no earlier than the first exit epoch.
  obtain ⟨firstLeNat, earliestLe⟩ := computeConsolidationEpochAndUpdateChurn_first churnOk
  have writtenKept := QueueKept.setValidator run.writtenOk
  have queueEq := writtenKept.queue
  change run.written.pendingConsolidations = state.pendingConsolidations at queueEq
  have sum := (Uint64.addChecked_ok_iff.mp run.withdrawalOk).2
  have assigned : run.churn.epoch ≠ FAR_FUTURE_EPOCH := by
    intro eq
    have bound := run.withdrawal.toNat_lt
    rw [eq] at sum
    have farNat : FAR_FUTURE_EPOCH.toNat = 18446744073709551615 := rfl
    rw [farNat] at sum
    omega
  have newRead : run.written.validators.data[sourceIndex.toNat]? =
      some { source with exitEpoch := run.churn.epoch, withdrawableEpoch := run.withdrawal } :=
    getValidator_eq_ok_iff.mp (getValidator_setValidator_self run.writtenOk)
  -- Each queued source has an exit, so it is not the new source and keeps its validator.
  have unchanged : ∀ witness : .pectra ≤ fork,
      ∀ c ∈ (state.pendingConsolidations witness).data.toList,
        run.written.validators.data[c.sourceIndex.toNat]? =
          state.validators.data[c.sourceIndex.toNat]? := by
    intro witness c mem
    have distinct : c.sourceIndex ≠ sourceIndex := by
      intro eq
      obtain ⟨v, read, -, -, assignedOld⟩ := (holds witness).2 c mem
      rw [eq, found] at read
      cases read
      exact assignedOld far
    have same := (getValidator_setValidator_of_ne run.writtenOk distinct).trans
      (getValidator_of_validators_eq churnRegistry c.sourceIndex)
    exact Option.ext fun v => by rw [← getValidator_eq_ok_iff, ← getValidator_eq_ok_iff, same]
  have inv : PendingConsolidationInvariant config run.result := by
    intro witness
    obtain ⟨unique, sources⟩ := holds witness
    have absent : sourceIndex ∉ ((state.pendingConsolidations witness).data.toList.map
        (·.sourceIndex)) := by
      intro mem
      obtain ⟨c, mem, eq⟩ := List.mem_map.mp mem
      obtain ⟨v, read, _, _, assigned⟩ := sources c mem
      rw [eq, found] at read
      cases read
      exact assigned far
    change (run.pending.data.toList.map (·.sourceIndex)).Nodup ∧ _
    rw [data, queueEq, Array.toList_push]
    refine ⟨?_, ?_⟩
    · simpa [List.map_append, List.nodup_append, unique] using absent
    · intro c mem
      simp only [List.mem_append, List.mem_singleton] at mem
      rcases mem with mem | rfl
      · obtain ⟨v, read, activation, ordered, assigned⟩ := sources c mem
        refine ⟨v, by rw [unchanged witness c mem]; exact read, ?_, ordered, assigned⟩
        change v.activationEpoch ≤ getCurrentEpoch run.written
        rw [show getCurrentEpoch run.written = getCurrentEpoch state from sameEpoch]
        exact activation
      · refine ⟨_, newRead, ?_, Nat.le_of_eq sum.symm, assigned⟩
        change source.activationEpoch ≤ getCurrentEpoch run.written
        rw [show getCurrentEpoch run.written = getCurrentEpoch state from sameEpoch]
        exact active
  refine ⟨inv, fun order => ⟨inv, fun witness => ?_⟩⟩
  · obtain ⟨sorted, sources⟩ := order.2 witness
    have newEarliest : run.written.earliestConsolidationEpoch witness = run.churn.epoch :=
      (congrFun writtenKept.earliest witness).trans churnEarliest
    have opened := UInt64.le_iff_toNat_le.mp earliestLe
    rw [sameEpoch]
    change (run.pending.data.toList.Pairwise fun a b => ∀ v w,
        run.written.validators.data[a.sourceIndex.toNat]? = some v →
          run.written.validators.data[b.sourceIndex.toNat]? = some w → v.slashed = false →
            v.withdrawableEpoch ≤ w.withdrawableEpoch) ∧
      ∀ c ∈ run.pending.data.toList, ∀ v,
        run.written.validators.data[c.sourceIndex.toNat]? = some v →
        (v.slashed = false → v.withdrawableEpoch.toNat ≤
          (run.written.earliestConsolidationEpoch witness).toNat +
            config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) ∧ _
    rw [data, queueEq, Array.toList_push, newEarliest, List.pairwise_append]
    -- Each queued unslashed source withdraws by the old earliest epoch plus the delay.
    --
    -- The new source withdraws at the new earliest epoch plus the delay, which is no sooner.
    refine ⟨⟨sorted.imp_of_mem fun memA memB order v w readA readB =>
        order v w (by rwa [unchanged witness _ memA] at readA)
          (by rwa [unchanged witness _ memB] at readB),
      List.pairwise_singleton _ _, fun a memA b memB v w readA readB unslashed => ?_⟩,
      fun c mem v read => ?_⟩
    · rw [List.mem_singleton.mp memB, newRead, Option.some.injEq] at readB
      subst readB
      rw [unchanged witness a memA] at readA
      have bounded := (sources a memA v readA).1 unslashed
      apply UInt64.le_iff_toNat_le.mpr
      simp only
      omega
    · rcases List.mem_append.mp mem with mem | mem
      · rw [unchanged witness c mem] at read
        obtain ⟨exact, late⟩ := sources c mem v read
        exact ⟨fun unslashed => by have := exact unslashed; omega, late⟩
      · rw [List.mem_singleton.mp mem, newRead, Option.some.injEq] at read
        subst read
        refine ⟨fun _ => ?_, ?_⟩ <;> simp only <;> omega

end PendingConsolidationsOrdered

/-- A queued consolidation keeps the queue apart, when it names two different validators.

The queue gains only the new pair, and the registry only grows. -/
private theorem PendingApart.queue {electra : .pectra ≤ fork}
    {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    (holds : PendingApart state)
    (found : state.validators.data[sourceIndex.toNat]? = some source)
    (distinct : sourceIndex ≠ targetIndex)
    (inside : targetIndex.toNat < state.validators.data.size)
    (ok : queueConsolidation config state electra sourceIndex source targetIndex = .ok after) :
    PendingApart after := by
  have frame := frame_queueConsolidation found ok
  have sourceInside := (Array.getElem?_eq_some_iff.mp found).1
  obtain ⟨run, rfl⟩ := queueConsolidation_steps ok
  have data := appendWithinLimit_data run.pendingOk
  have queueEq := (QueueKept.setValidator run.writtenOk).queue
  change run.written.pendingConsolidations = state.pendingConsolidations at queueEq
  intro witness c member
  change c ∈ run.pending.data.toList at member
  rw [data, queueEq, Array.toList_push] at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨apart, sourceOld, targetOld⟩ := holds witness c member
    exact ⟨apart, Nat.lt_of_lt_of_le sourceOld frame.registryGrows,
      Nat.lt_of_lt_of_le targetOld frame.registryGrows⟩
  · rw [List.mem_singleton.mp member]
    exact ⟨distinct, Nat.lt_of_lt_of_le sourceInside frame.registryGrows,
      Nat.lt_of_lt_of_le inside frame.registryGrows⟩

namespace PendingConsolidationsOrdered

variable {bound : Nat}

/-- A step at one slot keeps the order when it is tracked, and keeps the queue apart.

It keeps the queue, the earliest epoch and every withdrawal, and the registry only grows. -/
private theorem framedApart {track : Prop} {s t : BeaconState preset fork}
    (queue : QueueKept s t) (life : RegistryLifecycle s t) (withdrawal : WithdrawalKept s t)
    (slot : t.slot = s.slot)
    (holds : (track → PendingConsolidationsOrdered config (getCurrentEpoch s).toNat s) ∧
      PendingApart s) :
    (track → PendingConsolidationsOrdered config (getCurrentEpoch t).toNat t) ∧
      PendingApart t :=
  ⟨fun tracked => (holds.1 tracked).framed queue life withdrawal slot, holds.2.kept queue life⟩

/-- A consolidation request keeps the order when it is tracked, and keeps the queue apart.

The order needs a positive withdrawal delay, and the queue apart does not. -/
private theorem request {track : Prop} {electra : .pectra ≤ fork} {request : ConsolidationRequest}
    (holds : (track → PendingConsolidationsOrdered config (getCurrentEpoch state).toNat state) ∧
      PendingApart state)
    (delay : track → 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : processConsolidationRequest config state electra request = .ok after) :
    (track → PendingConsolidationsOrdered config (getCurrentEpoch after).toNat after) ∧
      PendingApart after := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switched⟩ |
    ⟨_, _, _, _, accepted, queued⟩
  · exact holds
  · exact framedApart (QueueKept.compounding switched)
      (registryLifecycle_switchToCompoundingValidator switched)
      (WithdrawalKept.compounding switched) (frame_switchToCompoundingValidator switched).slot holds
  · have active := accepted.sourceActive
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
    -- The target is found in the registry, by its pubkey.
    obtain ⟨found, -, index⟩ := Option.map_eq_some_iff.mp accepted.targetFirst
    -- The request names two different pubkeys, so two different indices.
    exact ⟨fun tracked => (queue (holds.1 tracked).1 accepted.sourceAt active.1
        accepted.sourceStays (delay tracked) queued).2 (holds.1 tracked),
      holds.2.queue accepted.sourceAt (consolidationRequest_indices_ne accepted.different
        accepted.sourceFirst accepted.targetFirst) (by omega) queued⟩

/-- Every epoch stage keeps the order for a fixed bound. -/
private theorem stage {stage : EpochStage} {s t : BeaconState preset fork}
    (edge : EpochStage.Edge config checks stage s t)
    (holds : PendingConsolidationsOrdered config bound s) :
    PendingConsolidationsOrdered config bound t := by
  by_cases electra : .pectra ≤ fork
  case neg =>
    exact ⟨fun witness => absurd witness electra, fun witness => absurd witness electra⟩
  by_cases pass : stage = .pendingConsolidations
  · subst pass
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
    exact (holds.consolidations edge).mono (Nat.le_max_left _ _)
  · obtain ⟨queue, life, withdrawal, slot⟩ := edge.withdrawalFrame electra pass
    exact holds.kept queue life withdrawal (by
      rw [show getCurrentEpoch t = getCurrentEpoch s from
        congrArg (computeEpochAtSlot preset) slot]
      exact UInt64.le_refl _)

/-- An epoch moves the bound from the current epoch to the next one, when the order is tracked.

The bound holds up to the pass of the pending consolidations, which raises it.

Every stage keeps the queue apart. -/
private theorem epoch {track : Prop}
    (holds : (track → PendingConsolidationsOrdered config (getCurrentEpoch state).toNat state) ∧
      PendingApart state)
    (ok : processEpoch config checks state = .ok after) :
    (track → PendingConsolidationsOrdered config (getCurrentEpoch state + 1).toNat after) ∧
      PendingApart after := by
  by_cases electra : .pectra ≤ fork
  case neg =>
    exact ⟨fun _ => ⟨fun witness => absurd witness electra, fun witness => absurd witness electra⟩,
      fun witness => absurd witness electra⟩
  -- Before the pass the bound is the current epoch, and after it the next one.
  let Before (rest : List EpochStage) (a : BeaconState preset fork) : Prop :=
    a.slot = state.slot ∧
      (track → .pendingConsolidations ∈ rest →
        PendingConsolidationsOrdered config (getCurrentEpoch state).toNat a) ∧
      (track → .pendingConsolidations ∉ rest →
        PendingConsolidationsOrdered config (getCurrentEpoch state + 1).toNat a) ∧
      PendingApart a
  have done : Before [] after := by
    refine (processEpoch_trace ok).induction_on Before
      ⟨rfl, fun tracked _ => holds.1 tracked, fun _ absent =>
        absurd (by simp [EpochStage.epochStages, EpochStage.prefixStages]) absent, holds.2⟩ ?_
    intro k rest a b computed ⟨slot, before, after, apart⟩
    have edge := EpochStage.action_cases.mp computed
    by_cases pass : k = .pendingConsolidations
    · subst pass
      simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
      refine ⟨(frame_processPendingConsolidations edge).slot.trans slot, ?_⟩
      have raised := fun tracked => (before tracked List.mem_cons_self).consolidations edge
      rw [show getCurrentEpoch a = getCurrentEpoch state from
        congrArg (computeEpochAtSlot preset) slot] at raised
      exact ⟨fun tracked _ => (raised tracked).mono (Nat.le_max_left _ _),
        fun tracked _ => (raised tracked).mono (Nat.le_max_right _ _),
        apart.consolidations edge⟩
    · have same : (EpochStage.pendingConsolidations ∈ k :: rest) ↔
          .pendingConsolidations ∈ rest := by
        simp only [List.mem_cons, Ne.symm pass, false_or]
      exact ⟨(edge.withdrawalFrame electra pass).2.2.2.trans slot,
        fun tracked present => (before tracked (same.mpr present)).stage edge,
        fun tracked absent => (after tracked (mt same.mp absent)).stage edge,
        apart.kept (edge.withdrawalFrame electra pass).1 (edge.withdrawalFrame electra pass).2.1⟩
  exact ⟨fun tracked => done.2.2.1 tracked List.not_mem_nil, done.2.2.2⟩

end PendingConsolidationsOrdered

section BlockWalk

private abbrev KeepsFrame (Held : BeaconState preset fork → Prop) :=
  ∀ {s t : BeaconState preset fork}, QueueKept s t → RegistryLifecycle s t →
    WithdrawalKept s t → t.slot = s.slot → Held s → Held t

variable (Held : BeaconState preset fork → Prop)
    (request : ∀ {s t : BeaconState preset fork} {electra : .pectra ≤ fork} {r},
      Held s → processConsolidationRequest config s electra r = .ok t → Held t)

include request in
private theorem processExecutionRequests_kept (framed : KeepsFrame Held)
    {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (holds : Held state) (ok : processExecutionRequests config state body electra = .ok after) :
    Held after := by
  simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at ok
  obtain ⟨_, deposits, _, withdrawals, consolidations⟩ := ok
  have first := foldlM_ok_invariant Held (fun _ _ _ h ok => framed
    (QueueKept.depositRequest ok) (registryLifecycle_processDepositRequest ok)
    (WithdrawalKept.depositRequest ok) (frame_processDepositRequest ok).slot h)
    holds deposits
  have second := foldlM_ok_invariant Held (fun _ _ _ h ok => framed
    (QueueKept.withdrawalRequest ok) (registryLifecycle_processWithdrawalRequest ok)
    (WithdrawalKept.withdrawalRequest ok) (frame_processWithdrawalRequest ok).slot h)
    first withdrawals
  exact foldlM_ok_invariant Held (fun _ _ _ h ok => request h ok) second consolidations

include request in
/-- A block keeps a property of the queue that framed steps and consolidation requests keep.

A block frame does not carry the queue, so each request reads its own queue lemma. -/
private theorem processBlock_kept (framed : KeepsFrame Held) (electra : .pectra ≤ fork)
    (holds : Held state)
    {block : BeaconBlock preset fork}
    (ok : processBlock config checks engine state block = .ok after) : Held after := by
  let Kept (a b : BeaconState preset fork) : Prop := Held a → Held b
  have trans {a b c : BeaconState preset fork} (one : Kept a b) (two : Kept b c) : Kept a c :=
    two ∘ one
  obtain ⟨run, rfl⟩ := processBlock_ok ok
  have head : Kept state run.input.result :=
    OperationsInput.step_of Kept (fun _ => id) trans
      (fun _ paid => QueueKept.parentPayload_of Kept (fun _ => id) trans
        (fun queue frame validators => framed queue
          (.of_data (congrArg (·.data) validators))
          (WithdrawalKept.of_data (congrArg (·.data) validators)) frame.slot)
        (fun ok => framed (QueueKept.withdrawalRequest ok)
          (registryLifecycle_processWithdrawalRequest ok) (WithdrawalKept.withdrawalRequest ok)
          (frame_processWithdrawalRequest ok).slot)
        (fun ok h => request h ok)
        (fun ok => framed (QueueKept.voluntaryExitRequest ok)
          (registryLifecycle_processVoluntaryExitRequest ok)
          (WithdrawalKept.voluntaryExitRequest ok) (frame_processVoluntaryExitRequest ok).slot)
        paid)
      (fun headed => by
        obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed
        exact framed rfl (.of_data rfl) .of_data rfl)
      (fun _ executed => framed (QueueKept.blockExecution executed)
        (.of_data (congrArg (·.data) (processBlockExecution_validators executed)))
        (WithdrawalKept.blockExecution executed)
        (frame_processBlockExecution executed).slot)
      (fun revealed => by
        obtain ⟨_, rfl⟩ := processRandao_eq revealed
        exact framed rfl (.of_data rfl) .of_data rfl)
      (fun _ voted => by
        obtain ⟨_, _, rest⟩ := processEth1Data_eq voted
        rw [← rest]
        exact framed rfl (.of_data rfl) .of_data rfl)
      (.of_run run.input)
  obtain ⟨_, _, _, proposersOk, slashingsOk, attestedOk, rest⟩ :=
    processOperations_folds_of Kept (fun _ => id) trans
      (fun deposited => framed (QueueKept.deposit electra deposited)
        (registryLifecycle_processDeposit deposited) (WithdrawalKept.blockDeposit electra deposited)
        (frame_processDeposit deposited).slot)
      (fun exited => framed (QueueKept.voluntary exited)
        (registryLifecycle_processVoluntaryExit exited)
        (WithdrawalKept.exit (processVoluntaryExit_initiates exited))
        (frame_processVoluntaryExit exited).slot)
      (fun changed => framed (QueueKept.bls changed)
        (registryLifecycle_processBlsToExecutionChange changed) (WithdrawalKept.bls changed)
        (frame_processBlsToExecutionChange changed).slot)
      (fun requested h => processExecutionRequests_kept Held request framed h requested)
      run.operatedOk
  have tail : Kept run.operated run.result :=
    run.syncedStep_of Kept (fun _ => id) fun _ synced => by
      obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
      exact framed rfl (.of_data rfl) .of_data rfl
  have p := foldlM_ok_invariant Held (fun _ _ _ h ok => framed (QueueKept.proposer ok)
    (registryLifecycle_processProposerSlashing ok) (WithdrawalKept.proposer ok)
    (frame_processProposerSlashing ok).slot h) (head holds) proposersOk
  have a := foldlM_ok_invariant Held (fun _ _ _ h ok => framed (QueueKept.attester ok)
    (registryLifecycle_processAttesterSlashing ok) (WithdrawalKept.attester ok)
    (frame_processAttesterSlashing ok).slot h) p slashingsOk
  have att := foldlM_ok_invariant Held (fun _ _ _ h ok => framed
    (QueueKept.attestation electra ok) (registryLifecycle_processAttestation ok)
    (WithdrawalKept.attestation ok) (frame_processAttestation ok).slot h) a attestedOk
  exact tail (rest att)

end BlockWalk

/-- Before PQ, the consolidation backlog fits the withdrawal delay for unregistered validators.

The earliest consolidation epoch plus the minimum withdrawal delay is at most a sum.

The sum is the fork epoch of PQ plus the delay for unregistered validators.

From PQ it holds vacuously. -/
def ConsolidationBacklogBounded (config : Config) {fork : Fork} (s : BeaconState preset fork) :
    Prop :=
  ∀ electra : .pectra ≤ fork, fork < .pq →
    (s.earliestConsolidationEpoch electra).toNat +
        config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
      config.PQ_FORK_EPOCH.toNat + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat

/-- Every state of a run has a consolidation backlog that fits, before PQ.

The earliest consolidation epoch only rises, so this bounds it at the upgrade to PQ. -/
def Run.ConsolidationBacklogsBounded {first : ForkedBeaconState preset} :
    {last : ForkedBeaconState preset} → Run config checks first last → Prop
  | _, .nil => ConsolidationBacklogBounded config first.state
  | last, .snoc pre _ =>
    pre.ConsolidationBacklogsBounded ∧ ConsolidationBacklogBounded config last.state

/-- A run whose states have a backlog that fits ends at a state with a backlog that fits. -/
theorem Run.ConsolidationBacklogsBounded.last {first last : ForkedBeaconState preset}
    {run : Run config checks first last} (holds : run.ConsolidationBacklogsBounded) :
    ConsolidationBacklogBounded config last.state := by
  cases run with
  | nil => exact holds
  | snoc pre _ => exact holds.2

/-- A prefix of a run whose states have a backlog that fits has a backlog that fits. -/
theorem Run.ConsolidationBacklogsBounded.prefix {first middle last : ForkedBeaconState preset}
    {pre : Run config checks first middle} {tail : Run config checks middle last}
    (holds : (pre.append tail).ConsolidationBacklogsBounded) :
    pre.ConsolidationBacklogsBounded := by
  induction tail with
  | nil => exact holds
  | snoc tail _ ih => exact ih holds.1

/-- A run from PQ on extends a run whose states have a backlog that fits.

Each state from PQ on has a backlog that fits vacuously. -/
theorem Run.ConsolidationBacklogsBounded.append {first middle last : ForkedBeaconState preset}
    {pre : Run config checks first middle} (holds : pre.ConsolidationBacklogsBounded)
    (late : .pq ≤ middle.fork) (tail : Run config checks middle last) :
    (pre.append tail).ConsolidationBacklogsBounded := by
  induction tail with
  | nil => exact holds
  | snoc tail step ih =>
    refine ⟨ih, fun _ early => absurd early (Nat.not_lt_of_le ?_)⟩
    exact Nat.le_trans late (Nat.le_trans (fork_le_of_chainSteps tail.chainSteps)
      step.chainStep.fork_le)

/-- Before PQ, the queue is empty or the backlog fits.

The empty case covers the upgrade to Electra, which starts the queue empty. -/
private def BacklogAt (config : Config) {fork : Fork} (s : BeaconState preset fork) : Prop :=
  ∀ electra : .pectra ≤ fork, fork < .pq →
    (s.pendingConsolidations electra).data.toList = [] ∨
      (s.earliestConsolidationEpoch electra).toNat +
          config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
        config.PQ_FORK_EPOCH.toNat + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat

/-- A slot keeps the earliest consolidation epoch, with the epoch transition when it ends one. -/
private theorem advanceSlot_earliest (ok : advanceSlot config checks state = .ok after) :
    after.earliestConsolidationEpoch = state.earliestConsolidationEpoch := by
  obtain ⟨⟨next, nextOk, cached, cachedOk, epoched, epochedOk⟩, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cacheEq⟩ := processSlot_ok cachedOk
  have kept : epoched.earliestConsolidationEpoch = cached.earliestConsolidationEpoch := by
    obtain ⟨_, epoch⟩ | ⟨_, rfl⟩ := processEpochIfLastSlot_cases epochedOk
    · exact (processEpoch_trace epoch).induction_on
        (fun _ s => s.earliestConsolidationEpoch = cached.earliestConsolidationEpoch) rfl
        (fun _ _ _ _ action h => (EpochStage.action_cases.mp action).consolidationEarliest.trans h)
    · rfl
  exact kept.trans (by rw [cacheEq])

/-- A slot keeps a backlog that fits, since it keeps the earliest consolidation epoch. -/
theorem ConsolidationBacklogBounded.of_advanceSlot
    (holds : ConsolidationBacklogBounded config state)
    (ok : advanceSlot config checks state = .ok after) : ConsolidationBacklogBounded config after :=
  fun electra early => by
    rw [advanceSlot_earliest ok]
    exact holds electra early

/-- Every upgrade keeps the queue empty or the backlog fitting, up to PQ. -/
private theorem BacklogAt.upgrade {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (holds : BacklogAt config pre.state) (ok : upgradeNext config checks pre = .ok post) :
    BacklogAt config post.val.state :=
  upgradeNext_pending (P := fun s => BacklogAt config s)
    (fun _ before electra => absurd electra (Nat.not_le_of_lt before))
    (fun _ _ empty electra _ => .inl (empty electra))
    (fun {_ _ s t} electra later _ _ _ _ queue earliest held witness early => by
      rcases held electra (Nat.lt_of_le_of_lt (Nat.le_refl _) (by
        exact Nat.lt_of_le_of_lt (Nat.le_refl _) ‹_›)) with empty | fits
      · exact .inl (by rw [queue]; exact empty)
      · exact .inr (by rw [earliest]; exact fits))
    (fun _ _ _ _ _ late => absurd late (Nat.lt_irrefl _))
    holds ok

/-- An upgrade reaches PQ only from Heze, through the upgrade to PQ. -/
theorem upgradeNext_cases {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (ok : upgradeNext config checks pre = .ok post) :
    post.val.fork < .pq ∨ ∃ (s : BeaconState preset .hegota) (t : BeaconState preset .pq),
      pre = ⟨.hegota, s⟩ ∧ post.val = ⟨.pq, t⟩ ∧ upgradeToPq config s = .ok t := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  case hegota =>
    obtain ⟨t, upgraded, rfl⟩ := ok
    exact .inr ⟨state, t, rfl, rfl, upgraded⟩
  all_goals
    obtain ⟨_, _, rfl⟩ := ok
    exact .inl (by dsimp only; decide)

namespace PendingConsolidationsOrdered

variable {bound : Nat}

/-- A block keeps the queue ordered at the current epoch and apart, step by step of the block. -/
private theorem block {track : Prop}
    -- The queue is ordered at the current epoch of `state`.
    (holds : (track → PendingConsolidationsOrdered config (getCurrentEpoch state).toNat state) ∧
      -- The queue is apart.
      PendingApart state)
    -- The withdrawal delay is positive.
    (delay : track → 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- A block.
    {block : BeaconBlock preset fork}
    -- The block takes `state` to `after`.
    (ok : processBlock config checks engine state block = .ok after) :
    -- The queue is ordered at the current epoch of `after`.
    (track → PendingConsolidationsOrdered config (getCurrentEpoch after).toNat after) ∧
      -- The queue stays apart.
      PendingApart after := by
  -- A block frame does not carry the queue, so each step reads its own queue lemma.
  by_cases electra : .pectra ≤ fork
  · exact processBlock_kept (fun s => (track → PendingConsolidationsOrdered config
      (getCurrentEpoch s).toNat s) ∧ PendingApart s)
      (fun h ok => request h delay ok) framedApart electra holds ok
  · exact ⟨fun _ => ⟨fun witness => absurd witness electra, fun witness => absurd witness electra⟩,
      fun witness => absurd witness electra⟩

/-- A slot keeps the order when it is tracked, and an epoch boundary moves the bound.

The epoch boundary is the only case where the current epoch grows, by exactly one.

A slot keeps the queue apart. -/
private theorem advance {track : Prop}
    (holds : (track → PendingConsolidationsOrdered config (getCurrentEpoch state).toNat state) ∧
      PendingApart state)
    (ok : advanceSlot config checks state = .ok after) :
    (track → PendingConsolidationsOrdered config (getCurrentEpoch after).toNat after) ∧
      PendingApart after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have first :
      (track → PendingConsolidationsOrdered config (getCurrentEpoch run.cached).toNat run.cached) ∧
      PendingApart run.cached := by
    rw [cachedEq]; exact holds
  have cachedEpoch : getCurrentEpoch run.cached = getCurrentEpoch state := by rw [cachedEq]; rfl
  have bounded := run.next.toNat_lt
  have sum := run.next_toNat
  have slotEpoch := getCurrentEpoch_toNat state
  have nextEpoch := getCurrentEpoch_toNat run.result
  simp only at nextEpoch
  have below := Nat.div_le_self state.slot.toNat preset.SLOTS_PER_EPOCH.toNat
  have second : ∃ bound, (track → PendingConsolidationsOrdered config bound run.epoched) ∧
      run.epoched.slot = state.slot ∧
      (getCurrentEpoch run.result).toNat ≤ bound ∧ PendingApart run.epoched := by
    obtain ⟨last, epochedOk⟩ | ⟨inside, same⟩ := processEpochIfLastSlot_cases run.epochedOk
    · refine ⟨_, (epoch first epochedOk).1, ?_, ?_, (epoch first epochedOk).2⟩
      · obtain ⟨justified, justifiedOk, frame⟩ := processEpoch_frame epochedOk
        rw [frame.slot, processJustificationAndFinalization_slot justifiedOk, cachedEq]
      · rw [nextEpoch, nextSlot_epoch_of_boundary sum last, cachedEpoch, UInt64.toNat_add,
          slotEpoch]
        simp only [UInt64.toNat_one]
        omega
    · rw [same]
      refine ⟨_, first.1, by rw [cachedEq], ?_, first.2⟩
      rw [nextEpoch, nextSlot_epoch_of_inside sum inside, cachedEpoch, slotEpoch]
  obtain ⟨bound, held, slot, le, apart⟩ := second
  have forward : getCurrentEpoch run.epoched ≤ getCurrentEpoch run.result := by
    apply UInt64.le_iff_toNat_le.mpr
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
    simp only [slot, sum]
    exact Nat.div_le_div_right (Nat.le_succ _)
  exact ⟨fun tracked => ((held tracked).kept (t := run.result) rfl (.of_data rfl)
    (WithdrawalKept.of_data rfl) forward).mono le, apart.kept rfl (.of_data rfl)⟩

/-- An upgrade keeps the queue apart, and keeps the order up to PQ.

The upgrade to PQ lowers to the fork epoch the exit of each unregistered source that exits later.

Its withdrawable epoch can then exceed that exit plus the minimum withdrawal delay. -/
private theorem upgrade {track : Prop} {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (holds : (pre.fork < .pq → track → PendingConsolidationsOrdered config bound pre.state) ∧
      PendingApart pre.state)
    (ok : upgradeNext config checks pre = .ok post) :
    (post.val.fork < .pq → track → PendingConsolidationsOrdered config bound post.val.state) ∧
      PendingApart post.val.state :=
  upgradeNext_pending (P := fun {f} s =>
      (f < .pq → track → PendingConsolidationsOrdered config bound s) ∧ PendingApart s)
    (fun _ before => ⟨fun _ _ => ⟨fun electra => absurd electra (Nat.not_le_of_lt before),
      fun electra => absurd electra (Nat.not_le_of_lt before)⟩,
      fun electra => absurd electra (Nat.not_le_of_lt before)⟩)
    (fun _ _ empty => ⟨fun _ _ => ⟨fun electra => by simp [empty electra],
      fun electra => by simp [empty electra]⟩, fun electra => by simp [empty electra]⟩)
    (fun {_ _ s t} electra later early _ slot validators queue earliest holds => by
      have epoch : getCurrentEpoch t = getCurrentEpoch s := by
        simp only [getCurrentEpoch, slot]
      refine ⟨fun _ tracked => ⟨fun _ => ?_, fun _ => ?_⟩, fun _ => ?_⟩
      · simpa only [queue, validators, epoch] using (holds.1 early tracked).1 electra
      · simpa only [queue, validators, earliest] using (holds.1 early tracked).2 electra
      · simpa only [queue, validators] using holds.2 electra)
    (fun {s t} _ size queue holds => ⟨fun late => absurd late (Nat.lt_irrefl _),
      fun electra c member => by
        rw [queue] at member
        rw [size]
        exact holds.2 (by decide) c member⟩)
    holds ok

/-- The upgrade to PQ keeps the order when the backlog fits.

An unslashed source withdraws by the earliest consolidation epoch plus the minimum delay.

That is at most the fork epoch plus the unregistered delay, the least epoch the upgrade lowers to.

So the upgrade keeps each unslashed source no later than each source behind it. -/
private theorem pqUpgrade {s : BeaconState preset .hegota} {t : BeaconState preset .pq}
    (ok : upgradeToPq config s = .ok t)
    (holds : PendingConsolidationsOrdered config (getCurrentEpoch s).toNat s)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (backlog : ∀ electra : .pectra ≤ Fork.hegota,
      (s.pendingConsolidations electra).data.toList = [] ∨
        (s.earliestConsolidationEpoch electra).toNat +
            config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
          (getCurrentEpoch s).toNat + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    PendingConsolidationsOrdered config (getCurrentEpoch t).toNat t := by
  have queue : (t.pendingConsolidations (by decide)).data =
      (s.pendingConsolidations (by decide)).data := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp ok
    rfl
  have earliest : t.earliestConsolidationEpoch (by decide) =
      s.earliestConsolidationEpoch (by decide) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp ok
    rfl
  have epoch : getCurrentEpoch t = getCurrentEpoch s := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp ok
    rfl
  have electra : Fork.pectra ≤ .hegota := by decide
  obtain ⟨unique, sources⟩ := holds.1 electra
  obtain ⟨sorted, bounds⟩ := holds.2 electra
  -- Each source at `t` is the migrated source at `s`: it keeps its flag and withdraws no later.
  have migrated : ∀ c ∈ (s.pendingConsolidations electra).data.toList, ∀ w,
      t.validators.data[c.sourceIndex.toNat]? = some w → ∃ v,
        s.validators.data[c.sourceIndex.toNat]? = some v ∧ w.slashed = v.slashed ∧
        PqMigrated config s c.sourceIndex.toNat.toUInt64 v w := by
    intro c mem w read
    obtain ⟨v, found, -, -, -⟩ := sources c mem
    obtain ⟨w', read', holds⟩ := upgradeToPq_validator ok found
    obtain rfl := Option.some.inj (read'.symm.trans read)
    exact ⟨v, found, holds.kept.1, holds⟩
  refine ⟨fun witness => ?_, fun witness => ?_⟩
  · -- The invariant: the upgrade keeps each activation and each delay up to the unregistered one.
    rw [queue, epoch]
    refine ⟨unique, fun c mem => ?_⟩
    obtain ⟨v, read, active, lower, assigned⟩ := sources c mem
    obtain ⟨w, read', holds⟩ := upgradeToPq_validator ok read
    exact ⟨w, read', by rw [holds.activationEpoch]; exact active,
      holds.withdrawalDelay delays lower, holds.exitEpoch_ne assigned⟩
  have sameQueue : (t.pendingConsolidations witness).data.toList =
      (s.pendingConsolidations electra).data.toList := by rw [queue]
  rw [sameQueue, earliest, epoch]
  -- A queue with a source is not empty, so the backlog fits.
  have fits : ∀ c ∈ (s.pendingConsolidations electra).data.toList,
      (s.earliestConsolidationEpoch electra).toNat +
          config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
        (getCurrentEpoch s).toNat + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat :=
    fun c mem => (backlog electra).resolve_left (List.ne_nil_of_mem mem)
  refine ⟨sorted.imp_of_mem fun memA memB order v' w' readA readB unslashed => ?_,
    fun c mem w read => ?_⟩
  · obtain ⟨v, foundA, flagA, movedA⟩ := migrated _ memA v' readA
    obtain ⟨w, foundB, -, movedB⟩ := migrated _ memB w' readB
    rw [flagA] at unslashed
    have lowerA := movedA.withdrawableEpoch_le
    have lowerB := movedB.withdrawableEpoch_le
    have order := UInt64.le_iff_toNat_le.mp (order v w foundA foundB unslashed)
    have opened := (bounds _ memA v foundA).1 unslashed
    have room := fits _ memA
    apply UInt64.le_iff_toNat_le.mpr
    omega
  · obtain ⟨v, found, flag, moved⟩ := migrated c mem w read
    obtain ⟨exact, late⟩ := bounds c mem v found
    have lower := moved.withdrawableEpoch_le
    refine ⟨fun unslashed => ?_, ?_⟩
    · have := exact (flag ▸ unslashed)
      omega
    · omega

/-- The upgrades due at a slot keep the queue apart at every fork, and the order when tracked.

The upgrade to PQ needs a positive withdrawal delay, and the unregistered delay at least that.

It also needs a backlog that fits. -/
private theorem upgrades {track : Prop} {forked y : ForkedBeaconState preset}
    (holds : (track →
        PendingConsolidationsOrdered config (getCurrentEpoch forked.state).toNat forked.state) ∧
      PendingApart forked.state)
    (ok : processUpgrades config checks forked = .ok y)
    (delay : track → .pq ≤ y.fork → 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : track → .pq ≤ y.fork → config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (backlog : track → .pq ≤ y.fork → BacklogAt config forked.state) :
    (track →
        PendingConsolidationsOrdered config (getCurrentEpoch y.state).toNat y.state) ∧
      PendingApart y.state := by
  let D := 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ∧
    config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat
  -- Each upgrade keeps the order, the queue apart, the slot and the fitting backlog.
  --
  -- The upgrade to PQ asks for a positive delay, the two delays in order and the backlog.
  have rest := processUpgrades_induction_due (forked := forked)
    (property := fun post =>
      (track → (.pq ≤ post.fork → D ∧ BacklogAt config forked.state) →
        PendingConsolidationsOrdered config (getCurrentEpoch forked.state).toNat post.state) ∧
        PendingApart post.state ∧ post.state.slot = forked.state.slot ∧
        (BacklogAt config forked.state → BacklogAt config post.state))
    (fun {pre post} due ⟨ordered, apart, slot, fits⟩ stepOk => by
      have slotPost := (upgradeFrame_upgradeNext stepOk).slot.trans slot
      have start := fork_lt_pq_of_upgradeNext stepOk
      refine ⟨?_, (upgrade (track := False) (bound := 0) ⟨fun _ h => h.elim, apart⟩ stepOk).2,
        slotPost, fun held => (fits held).upgrade stepOk⟩
      rcases upgradeNext_cases stepOk with early | ⟨s, t, rfl, same, upgraded⟩
      · have done := upgrade (track := track) (bound := (getCurrentEpoch forked.state).toNat)
          ⟨fun _ tracked => ordered tracked fun late => absurd late (Nat.not_le_of_lt start),
            apart⟩ stepOk
        exact fun tracked _ => done.1 early tracked
      · obtain ⟨⟨postFork, postState⟩, later⟩ := post
        simp only [ForkedBeaconState.mk.injEq] at same
        obtain ⟨rfl, same⟩ := same
        obtain rfl := eq_of_heq same
        intro tracked conditions
        obtain ⟨⟨positive, ordersDelays⟩, start⟩ := conditions (Nat.le_refl _)
        have epochS : getCurrentEpoch s = getCurrentEpoch forked.state :=
          congrArg (computeEpochAtSlot preset) slot
        -- The upgrade is due at the fork epoch of PQ.
        have atFork : (getCurrentEpoch s).toNat = config.PQ_FORK_EPOCH.toNat := by
          simp only [upgradeDue, Config.nextConsensusFork, Option.any_some, Bool.and_eq_true,
            beq_iff_eq] at due
          exact congrArg UInt64.toNat due.2
        have orderedS := ordered tracked fun late => absurd late (by dsimp only; decide)
        rw [← epochS] at orderedS
        have done := pqUpgrade upgraded orderedS positive ordersDelays
          (fun electra => by
            rcases fits start electra (by dsimp only; decide) with empty | bounded
            · exact .inl empty
            · exact .inr (by rw [atFork]; exact bounded))
        have epochT : getCurrentEpoch postState = getCurrentEpoch forked.state :=
          congrArg (computeEpochAtSlot preset) slotPost
        rw [← epochT]
        exact done)
    ⟨fun tracked _ => holds.1 tracked, holds.2, rfl, id⟩ ok
  have epochY : getCurrentEpoch y.state = getCurrentEpoch forked.state :=
    congrArg (computeEpochAtSlot preset) (processUpgrades_slot ok)
  rw [epochY]
  exact ⟨fun tracked => rest.1 tracked fun late =>
      ⟨⟨delay tracked late, delays tracked late⟩, backlog tracked late⟩,
    rest.2.1⟩

/-- A step keeps the queue apart at every fork, and keeps the order when tracked.

The order needs a positive withdrawal delay.

A step into PQ also needs the unregistered delay at least that, and a backlog that fits. -/
private theorem step {track : Prop} {x y : ForkedBeaconState preset}
    (step : Step config checks x y)
    (holds : (track →
        PendingConsolidationsOrdered config (getCurrentEpoch x.state).toNat x.state) ∧
      PendingApart x.state)
    (delay : track → 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : track → .pq ≤ y.fork → config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (backlog : track → .pq ≤ y.fork → ConsolidationBacklogBounded config x.state) :
    (track →
        PendingConsolidationsOrdered config (getCurrentEpoch y.state).toNat y.state) ∧
      PendingApart y.state := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, slotOk, upgraded⟩ := bind_ok_iff.mp ok
    -- The backlog at the start of the slot carries to the slot it reaches.
    exact upgrades (forked := ⟨_, advanced⟩) (advance (track := track) holds slotOk) upgraded
      (fun tracked _ => delay tracked) delays fun tracked late electra early =>
        .inr (by rw [advanceSlot_earliest slotOk]; exact backlog tracked late electra early)
  | block engine signed due ok =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    exact block (track := track) holds delay run.processedOk

end PendingConsolidationsOrdered

namespace PendingConsolidationsSound

/-- The sound queue keeps the invariant of the pending consolidations. -/
theorem invariant {f : Fork} {s : BeaconState preset f}
    (holds : PendingConsolidationsSound config s) :
    PendingConsolidationInvariant config s :=
  holds.1.1

/-- A block keeps the queue sound, when the withdrawal delay is positive. -/
theorem processBlock (holds : PendingConsolidationsSound config state)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {block : BeaconBlock preset fork}
    (ok : processBlock config checks engine state block = .ok after) :
    PendingConsolidationsSound config after :=
  let done := PendingConsolidationsOrdered.block (track := True) ⟨fun _ => holds.1, holds.2⟩
    (fun _ => delay) ok
  ⟨done.1 trivial, done.2⟩

/-- A slot keeps the queue sound, with the epoch transition when it ends an epoch. -/
theorem advanceSlot (holds : PendingConsolidationsSound config state)
    (ok : advanceSlot config checks state = .ok after) :
    PendingConsolidationsSound config after :=
  let done := PendingConsolidationsOrdered.advance (track := True) ⟨fun _ => holds.1, holds.2⟩ ok
  ⟨done.1 trivial, done.2⟩

/-- The upgrades due at a slot keep the queue sound.

The upgrade to PQ needs a positive withdrawal delay, and the unregistered delay at least that.

It also needs a backlog that fits. -/
theorem processUpgrades {forked upgraded : ForkedBeaconState preset}
    (holds : PendingConsolidationsSound config forked.state)
    (ok : processUpgrades config checks forked = .ok upgraded)
    (delay : .pq ≤ upgraded.fork → 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : .pq ≤ upgraded.fork → config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (backlog : .pq ≤ upgraded.fork → ConsolidationBacklogBounded config forked.state) :
    PendingConsolidationsSound config upgraded.state :=
  let done := PendingConsolidationsOrdered.upgrades (track := True) ⟨fun _ => holds.1, holds.2⟩ ok
    (fun _ => delay) (fun _ => delays)
    (fun _ late electra early => .inr (backlog late electra early))
  ⟨done.1 trivial, done.2⟩

/-- An upgrade before PQ keeps the queue sound. -/
theorem upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (holds : PendingConsolidationsSound config pre.state)
    (ok : upgradeNext config checks pre = .ok post) (early : post.val.fork < .pq) :
    PendingConsolidationsSound config post.val.state := by
  have done := PendingConsolidationsOrdered.upgrade (track := True)
    (bound := (getCurrentEpoch pre.state).toNat) ⟨fun _ _ => holds.1, holds.2⟩ ok
  have epoch : getCurrentEpoch post.val.state = getCurrentEpoch pre.state :=
    congrArg (computeEpochAtSlot preset) (upgradeFrame_upgradeNext ok).slot
  exact ⟨by rw [epoch]; exact done.1 early trivial, done.2⟩

end PendingConsolidationsSound

/-- An epoch stage keeps the order of the pending consolidations at the current epoch.

So the state before each stage of an epoch has it, up to the pass that moves the bound. -/
theorem EpochStage.Edge.pendingConsolidationsOrdered {stage : EpochStage}
    {s t : BeaconState preset fork} (edge : EpochStage.Edge config checks stage s t)
    (holds : PendingConsolidationsOrdered config (getCurrentEpoch s).toNat s) :
    PendingConsolidationsOrdered config (getCurrentEpoch t).toNat t := by
  by_cases electra : .pectra ≤ fork
  case neg =>
    exact ⟨fun witness => absurd witness electra, fun witness => absurd witness electra⟩
  have slot : t.slot = s.slot := by
    by_cases pass : stage = .pendingConsolidations
    · subst pass
      simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
      exact (frame_processPendingConsolidations edge).slot
    · exact (edge.withdrawalFrame electra pass).2.2.2
  rw [show getCurrentEpoch t = getCurrentEpoch s from congrArg (computeEpochAtSlot preset) slot]
  exact holds.stage edge

/-- From genesis, each pending consolidation of a run names two validators of the registry.

The queue is also ordered under three conditions.

- The withdrawal delay is positive.
- From PQ, the unregistered delay is at least the minimum one.
- From PQ, the backlog of the run fits. -/
private theorem Run.pendingConsolidationsOrdered_apart {g x : ForkedBeaconState preset}
    (run : Run config checks g x)
    (genesis : Genesis (config := config) (checks := checks) g) :
    (0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat →
        (.pq ≤ x.fork → config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
          config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) →
        (.pq ≤ x.fork → run.ConsolidationBacklogsBounded) →
        PendingConsolidationsOrdered config (getCurrentEpoch x.state).toNat x.state) ∧
      PendingApart x.state := by
  induction run with
  | nil =>
    have notElectra : ¬ Fork.pectra ≤ _ :=
      Nat.not_le_of_lt (Nat.lt_trans genesis.before (by decide))
    exact ⟨fun _ _ _ => ⟨fun electra => absurd electra notElectra,
      fun electra => absurd electra notElectra⟩, fun electra => absurd electra notElectra⟩
  | @snoc middle last pre step ih =>
    have forward := step.chainStep.fork_le
    have done := PendingConsolidationsOrdered.step (track :=
        0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ∧
        (.pq ≤ last.fork → config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
          config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) ∧
        (.pq ≤ last.fork → (Run.snoc pre step).ConsolidationBacklogsBounded)) step
      ⟨fun ⟨delay, delays, backlog⟩ => ih.1 delay (fun late => delays (Nat.le_trans late forward))
        (fun late => (backlog (Nat.le_trans late forward)).1), ih.2⟩
      (fun tracked => tracked.1) (fun tracked => tracked.2.1)
      (fun tracked late => (tracked.2.2 late).1.last)
    exact ⟨fun delay delays backlog => done.1 ⟨delay, delays, backlog⟩, done.2⟩

/-- From genesis, the pending consolidations of a run are ordered.

So no pending source can withdraw at the current epoch, whether it is slashed or not.

From PQ it assumes two delays in order and a backlog that fits before the upgrade.

The upgrade lowers the withdrawable epoch of an unslashed unregistered source.

It lowers it to the fork epoch plus a delay.

The delay is the one for unregistered validators.

A source ahead of it can withdraw later than that only if the backlog does not fit. -/
theorem Run.pendingConsolidationsOrdered {g x : ForkedBeaconState preset}
    (run : Run config checks g x)
    (genesis : Genesis (config := config) (checks := checks) g)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : .pq ≤ x.fork → config.WithdrawalDelaysOrdered)
    (backlog : .pq ≤ x.fork → run.ConsolidationBacklogsBounded) :
    PendingConsolidationsOrdered config (getCurrentEpoch x.state).toNat x.state :=
  (run.pendingConsolidationsOrdered_apart genesis).1 delay delays backlog

/-- From genesis, the pending consolidations of a run are ordered, before PQ. -/
theorem Run.pendingConsolidationsOrdered_of_lt_pq {g x : ForkedBeaconState preset}
    (run : Run config checks g x)
    (genesis : Genesis (config := config) (checks := checks) g)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) (early : x.fork < .pq) :
    PendingConsolidationsOrdered config (getCurrentEpoch x.state).toNat x.state :=
  run.pendingConsolidationsOrdered genesis delay (fun late => absurd late (Nat.not_le_of_lt early))
    (fun late => absurd late (Nat.not_le_of_lt early))

/-- From genesis, each pending consolidation of a run has two validators, at every fork.

Its source is not its target.

A request with equal keys switches credentials instead.

Different keys name different indices. -/
theorem Run.pendingConsolidations_apart {g x : ForkedBeaconState preset}
    (run : Run config checks g x)
    (genesis : Genesis (config := config) (checks := checks) g) :
    ∀ electra : .pectra ≤ x.fork, ∀ c ∈ (x.state.pendingConsolidations electra).data.toList,
      c.sourceIndex ≠ c.targetIndex :=
  fun electra c member => ((run.pendingConsolidationsOrdered_apart genesis).2 electra c member).1

/-- From genesis, each pending consolidation of a run has a target in the registry, at every fork.

A request finds its target by pubkey in the registry, which only grows. -/
theorem Run.pendingConsolidation_targets {g x : ForkedBeaconState preset}
    (run : Run config checks g x)
    (genesis : Genesis (config := config) (checks := checks) g) :
    ∀ electra : .pectra ≤ x.fork, ∀ c ∈ (x.state.pendingConsolidations electra).data.toList,
      c.targetIndex.toNat < x.state.validators.data.size :=
  fun electra c member =>
    ((run.pendingConsolidationsOrdered_apart genesis).2 electra c member).2.2

namespace PendingConsolidationInvariant

private theorem block (holds : PendingConsolidationInvariant config state)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {block : BeaconBlock preset fork}
    (ok : processBlock config checks engine state block = .ok after) :
    PendingConsolidationInvariant config after := by
  by_cases electra : .pectra ≤ fork
  case neg => exact fun witness => absurd witness electra
  apply processBlock_kept (PendingConsolidationInvariant config) _
    (fun queue life wd slot h => h.framed queue.queue life wd slot) electra holds ok
  intro s t e r h done
  rcases consolidationRequest_cases done with rfl | ⟨_, _, -, switched⟩ |
    ⟨_, _, _, _, accepted, queued⟩
  · exact h
  · exact h.framed (QueueKept.compounding switched).queue
      (registryLifecycle_switchToCompoundingValidator switched)
      (WithdrawalKept.compounding switched) (frame_switchToCompoundingValidator switched).slot
  · have active := accepted.sourceActive
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
    exact (PendingConsolidationsOrdered.queue h accepted.sourceAt active.1 accepted.sourceStays
      delay queued).1

private theorem advance (holds : PendingConsolidationInvariant config state)
    (ok : advanceSlot config checks state = .ok after) :
    PendingConsolidationInvariant config after := by
  obtain ⟨⟨next, nextOk, cached, cachedOk, epoched, epochedOk⟩, rfl⟩ := advanceSlot_steps ok
  have sum := AdvanceSlotRun.next_toNat ⟨next, nextOk, cached, cachedOk, epoched, epochedOk⟩
  obtain ⟨_, cacheEq⟩ := processSlot_ok cachedOk
  have first : PendingConsolidationInvariant config cached := by rw [cacheEq]; exact holds
  obtain ⟨kept, slot⟩ : PendingConsolidationInvariant config epoched ∧
      epoched.slot = cached.slot := by
    obtain ⟨_, epoch⟩ | ⟨_, rfl⟩ := processEpochIfLastSlot_cases epochedOk
    · exact (processEpoch_trace epoch).induction_on
        (fun _ s => PendingConsolidationInvariant config s ∧ s.slot = cached.slot) ⟨first, rfl⟩
        (fun _ _ _ _ action h => let edge := EpochStage.action_cases.mp action
          ⟨edge.pendingConsolidationInvariant h.1, edge.slot_eq.trans h.2⟩)
    · exact ⟨first, rfl⟩
  apply kept.kept (t := {epoched with slot := next}) rfl (.of_data rfl) .of_data
  apply UInt64.le_iff_toNat_le.mpr
  rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
  simp only [slot, cacheEq, sum]
  exact Nat.div_le_div_right (Nat.le_succ _)

private theorem upgrade {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (ok : upgradeNext config checks pre = .ok post)
    (holds : PendingConsolidationInvariant config pre.state)
    (delays : .pq ≤ post.val.fork → config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    PendingConsolidationInvariant config post.val.state := by
  let D := config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
    config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat
  apply upgradeNext_pending
    (P := fun {f} s => (.pq ≤ f → D) → PendingConsolidationInvariant config s)
    (fun _ before _ e => absurd e (Nat.not_le_of_lt before))
    (fun _ _ empty _ e => by simp [empty e]) _ _ (fun _ => holds) ok delays
  · intro f g s t e later early _ slot validators queue _ h _ _
    have epoch : getCurrentEpoch t = getCurrentEpoch s := congrArg (computeEpochAtSlot preset) slot
    simpa only [queue, validators, epoch] using h (fun pq => absurd pq (Nat.not_le_of_lt early)) e
  · intro s t upgraded _ queue h cond e
    -- The upgrade to PQ needs the unregistered delay to be at least the minimum delay.
    have d := cond (by decide)
    dsimp [D] at d
    have epoch : getCurrentEpoch t = getCurrentEpoch s := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp upgraded
      rfl
    rw [queue, epoch]
    obtain ⟨unique, sources⟩ := h (fun pq => absurd pq (by decide)) (by decide)
    refine ⟨unique, fun c mem => ?_⟩
    obtain ⟨v, read, active, lower, assigned⟩ := sources c mem
    obtain ⟨w, read', migrated⟩ := upgradeToPq_validator upgraded read
    exact ⟨w, read', by rw [migrated.activationEpoch]; exact active,
      migrated.withdrawalDelay d lower, migrated.exitEpoch_ne assigned⟩

end PendingConsolidationInvariant

/-- Pending sources are distinct and have activated.

Each has an assigned exit and can withdraw no earlier than that exit plus the minimum delay.

It assumes a positive minimum withdrawal delay, and from PQ an unregistered delay at least that. -/
theorem Run.pendingConsolidation_invariant {g x : ForkedBeaconState preset}
    -- A run from `g` to `x`.
    (run : Run config checks g x)
    -- The run starts at a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The fork of `x` is Electra or later.
    (electra : .pectra ≤ x.fork)
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : .pq ≤ x.fork → config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    -- The source indices of the queue are distinct.
    ((x.state.pendingConsolidations electra).data.toList.map (·.sourceIndex)).Nodup ∧
    -- Each queued source reads a validator `v` in the registry.
    ∀ c ∈ (x.state.pendingConsolidations electra).data.toList,
      ∃ v, x.state.validators.data[c.sourceIndex.toNat]? = some v ∧
        -- Its activation epoch is at or before the current epoch.
        v.activationEpoch ≤ getCurrentEpoch x.state ∧
        -- Its withdrawable epoch is at least the withdrawal delay after its exit epoch.
        v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
          -- Its exit epoch is set.
          v.withdrawableEpoch.toNat ∧ v.exitEpoch ≠ FAR_FUTURE_EPOCH := by
  suffices inv : PendingConsolidationInvariant config x.state from inv electra
  clear electra
  induction run with
  | nil => exact fun e => absurd e (Nat.not_le_of_lt (Nat.lt_trans genesis.before (by decide)))
  | snoc pre step ih =>
    cases step with
    | block engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      exact (ih delays).block delay blockRun.processedOk
    | slot ok =>
      obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
      let P (x : ForkedBeaconState preset) := (.pq ≤ x.fork →
        config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
          config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) →
          PendingConsolidationInvariant config x.state
      exact processUpgrades_induction (forked := ⟨_, advanced⟩) (property := P)
        (fun {a b} h ok d => PendingConsolidationInvariant.upgrade ok
          (h (fun pq => d (Nat.le_trans pq (Nat.le_of_lt b.property)))) d)
        (fun d => (ih d).advance slotOk) upgrades delays

/-- A consolidation request keeps every withdrawal of a validator with an exit.

A queued source has no exit before the request, so its new withdrawal is unconstrained. -/
private theorem WithdrawalKept.consolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (ok : processConsolidationRequest config state electra request = .ok after) :
    WithdrawalKept state after := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switched⟩ |
    ⟨sourceIndex, source, _, _, accepted, queued⟩
  · exact .of_data
  · exact .compounding switched
  · obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
    have written := run.writtenOk
    rw [setValidator_eq_setValidatorAt] at written
    have read : getValidatorAt run.churn.result.1 sourceIndex.toNat = .ok source := by
      rw [← getValidator_eq_getValidatorAt]
      exact getValidator_eq_ok_iff.mpr accepted.sourceAt
    obtain ⟨-, churnRegistry, -⟩ := computeConsolidationEpochAndUpdateChurn_earliest run.churned
    have kept := WithdrawalKept.setAt read written fun assigned =>
      absurd accepted.sourceStays assigned
    intro j w found assigned
    exact kept j w (by rw [churnRegistry]; exact found) assigned

/-- An upgrade before PQ keeps every withdrawal of a validator with an exit, and the registry. -/
theorem upgradeNext_withdrawalKept {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (ok : upgradeNext config checks pre = .ok post) (early : post.val.fork < .pq) :
    WithdrawalKept pre.state post.val.state ∧ RegistryLifecycle pre.state post.val.state :=
  upgradeNext_rel (fun s t => WithdrawalKept s t ∧ RegistryLifecycle s t)
    (fun one two => ⟨one.1.trans two.1 one.2, one.2.trans two.2⟩)
    (fun same => ⟨.of_data same, .of_data same⟩)
    (fun queued => by
      simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
        Except.ok.injEq] at queued
      obtain ⟨validator, found, _, -, _, -, _, set₁, _, set₂, rfl⟩ := queued
      obtain ⟨_, rfl⟩ := setBalance_ok set₁
      have kept := WithdrawalKept.set (old := validator) (by exact found) set₂
        (WithdrawalKept.kept_of_same rfl rfl)
      have reset := RegistryLifecycle.setValidator (old := validator) (by exact found) set₂
        ⟨fun _ => rfl, fun _ => rfl⟩
      exact ⟨(WithdrawalKept.trans (by exact WithdrawalKept.of_data) kept
          (by exact .of_data rfl)).trans .of_data (RegistryLifecycle.trans (by exact .of_data rfl)
          reset),
        RegistryLifecycle.trans (by exact .of_data rfl) (reset.trans (.of_data rfl))⟩)
    (fun excess => by
      obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes excess
      exact ⟨.of_data, .of_data rfl⟩)
    ok early

/-- From Electra, a block keeps every withdrawal of a validator with an exit, and the registry. -/
theorem processBlock_withdrawalKept (electra : .pectra ≤ fork)
    {block : BeaconBlock preset fork}
    (ok : processBlock config checks engine state block = .ok after) :
    WithdrawalKept state after ∧ RegistryLifecycle state after :=
  processBlock_kept (fun z => WithdrawalKept state z ∧ RegistryLifecycle state z)
    (fun h ok => ⟨h.1.trans (.consolidationRequest ok) h.2,
      h.2.trans (registryLifecycle_processConsolidationRequest ok)⟩)
    (fun _ life kept _ h => ⟨h.1.trans kept h.2, h.2.trans life⟩) electra
    ⟨.of_data, .refl _⟩ ok

/-- From Gloas, the payload of the parent keeps every withdrawal with an exit, and the registry. -/
theorem processParentExecutionPayload_withdrawalKept {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (ok : processParentExecutionPayload config checks state gloas body = .ok after) :
    WithdrawalKept state after ∧ RegistryLifecycle state after :=
  QueueKept.parentPayload_of (fun a b => WithdrawalKept a b ∧ RegistryLifecycle a b)
    (fun _ => ⟨.of_data, .refl _⟩) (fun one two => ⟨one.1.trans two.1 one.2, one.2.trans two.2⟩)
    (fun _ _ validators =>
      ⟨.of_data (congrArg (·.data) validators), .of_data (congrArg (·.data) validators)⟩)
    (fun ok => ⟨.withdrawalRequest ok, registryLifecycle_processWithdrawalRequest ok⟩)
    (fun ok => ⟨.consolidationRequest ok, registryLifecycle_processConsolidationRequest ok⟩)
    (fun ok => ⟨.voluntaryExitRequest ok, registryLifecycle_processVoluntaryExitRequest ok⟩) ok

/-- From Electra, epoch stages keep every withdrawal of a validator with an exit, and the registry.
-/
theorem EpochTrace.withdrawalKept {stages : List EpochStage}
    {s t : BeaconState preset fork} (electra : .pectra ≤ fork)
    (trace : EpochTrace (EpochStage.action config checks) stages s t) :
    WithdrawalKept s t ∧ RegistryLifecycle s t :=
  trace.induction_on (fun _ z => WithdrawalKept s z ∧ RegistryLifecycle s z) ⟨.of_data, .refl _⟩
    fun stage _ _ _ action h => by
      have edge := EpochStage.action_cases.mp action
      by_cases pass : stage = .pendingConsolidations
      · subst pass
        simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
        have same := congrArg (·.data) (processPendingConsolidations_kept edge).1
        exact ⟨h.1.trans (.of_data same) h.2, h.2.trans (.of_data same)⟩
      · obtain ⟨-, life, kept, -⟩ := edge.withdrawalFrame electra pass
        exact ⟨h.1.trans kept h.2, h.2.trans life⟩

/-- From Electra, a slot keeps every withdrawal of a validator with an exit, and the registry. -/
theorem advanceSlot_withdrawalKept (electra : .pectra ≤ fork)
    (ok : advanceSlot config checks state = .ok after) :
    WithdrawalKept state after ∧ RegistryLifecycle state after := by
  obtain ⟨⟨next, nextOk, cached, cachedOk, epoched, epochedOk⟩, rfl⟩ := advanceSlot_steps ok
  obtain ⟨writes, rfl⟩ := processSlot_ok cachedOk
  have second : WithdrawalKept (writes.apply state) epoched ∧
      RegistryLifecycle (writes.apply state) epoched := by
    obtain ⟨_, epoch⟩ | ⟨_, rfl⟩ := processEpochIfLastSlot_cases epochedOk
    · exact EpochTrace.withdrawalKept electra (processEpoch_trace epoch)
    · exact ⟨.of_data, .refl _⟩
  have cache : WithdrawalKept state (writes.apply state) := .of_data
  have life : RegistryLifecycle state epoched :=
    (RegistryLifecycle.of_data (state := state) (after := writes.apply state) rfl).trans second.2
  exact ⟨(cache.trans second.1 (.of_data rfl)).trans .of_data life, life.trans (.of_data rfl)⟩

/-- From Electra, a run that does not cross into PQ keeps every withdrawal with an exit. -/
private theorem Run.withdrawalKept {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (electra : .pectra ≤ x.fork) (within : PqUncrossed x.fork y.fork) :
    WithdrawalKept x.state y.state ∧ RegistryLifecycle x.state y.state := by
  induction run with
  | nil => exact ⟨.of_data, .refl _⟩
  | @snoc between last pre step ih =>
    have held := ih (within.prefix step.chainStep.fork_le)
    have middle := Nat.le_trans electra (fork_le_of_chainSteps pre.chainSteps)
    have last : WithdrawalKept between.state last.state ∧
        RegistryLifecycle between.state last.state := by
      cases step with
      | block engine signed due ok =>
        obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
        exact processBlock_withdrawalKept middle blockRun.processedOk
      | slot ok =>
        obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
        have first := advanceSlot_withdrawalKept middle slotOk
        exact processUpgrades_induction_within (forked := ⟨_, advanced⟩)
          (property := fun z => WithdrawalKept _ z.state ∧ RegistryLifecycle _ z.state)
          (fun h ok early => ⟨h.1.trans (upgradeNext_withdrawalKept ok early).1 h.2,
            h.2.trans (upgradeNext_withdrawalKept ok early).2⟩)
          first upgrades (pre.pqUncrossed_suffix within)
    exact ⟨held.1.trans last.1 held.2, held.2.trans last.2⟩

/-- A validator with an assigned exit withdraws no earlier, from Electra and within one side of PQ.

This holds along a run, then the cache step of the next slot, then any stages of the next epoch.

Only a slashing moves such a withdrawable epoch, and only later.

The upgrade to PQ can lower it, so the run must not cross that upgrade. -/
theorem Run.withdrawableEpoch_mono_epoch
    {x outer : ForkedBeaconState preset} {s t : BeaconState preset outer.fork}
    {stages : List EpochStage}
    (run : Run config checks x outer) (electra : .pectra ≤ x.fork)
    (within : PqUncrossed x.fork outer.fork)
    (cached : processSlot outer.state = .ok s)
    (trace : EpochTrace (EpochStage.action config checks) stages s t)
    (i : Nat) (v w : Validator)
    (before : x.state.validators.data[i]? = some v) (after : t.validators.data[i]? = some w)
    (assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    v.withdrawableEpoch ≤ w.withdrawableEpoch := by
  obtain ⟨kept, life⟩ := run.withdrawalKept electra within
  have late := Nat.le_trans electra (fork_le_of_chainSteps run.chainSteps)
  obtain ⟨writes, rfl⟩ := processSlot_ok cached
  have cache : WithdrawalKept outer.state (writes.apply outer.state) := .of_data
  have epoch := (EpochTrace.withdrawalKept late trace).1
  obtain ⟨z, read, bound, -⟩ :=
    (kept.trans (cache.trans epoch (.of_data rfl)) life) i v before assigned
  rw [after, Option.some.injEq] at read
  exact read ▸ bound

/-- Every pending consolidation of a state of a run names a source inside the registry.

It holds at every fork: a request names a source of the registry, which only grows. -/
theorem Run.pendingConsolidation_sources {g x : ForkedBeaconState preset}
    (run : Run config checks g x)
    (genesis : Genesis (config := config) (checks := checks) g) :
    PendingSources x.state :=
  fun electra c member => ((run.pendingConsolidationsOrdered_apart genesis).2 electra c member).2.1

/-- From Electra, registry updates preserve the withdrawable epoch of an assigned exit. -/
theorem processRegistryUpdates_withdrawableEpoch_of_assigned
    -- A preset, a fork, a configuration, and the states before and after.
    {preset : Preset} {fork : Fork} {config : Config}
    {state after : BeaconState preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The registry updates take `state` to `after`.
    (ok : processRegistryUpdates config state = .ok after)
    -- The position `i` of the registry holds `v`.
    (i : Nat) (v : Validator) (found : state.validators.data[i]? = some v)
    -- The exit epoch of `v` is set.
    (assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    -- After the updates, the position `i` holds a validator `w`.
    ∃ w : Validator, after.validators.data[i]? = some w ∧
      -- It keeps the withdrawable epoch of `v`.
      w.withdrawableEpoch = v.withdrawableEpoch :=
  (WithdrawalKept.registry_exact electra ok).2 i v found assigned

/-- The registry updates keep the withdrawable epochs of assigned exits. -/
theorem withdrawableKept_processRegistryUpdates {f : Fork} {s t : BeaconState preset f}
    (ok : processRegistryUpdates config s = .ok t) : WithdrawableKept s t := by
  intro i v w old new assigned
  obtain ⟨kept, found, same⟩ : ∃ w : Validator, t.validators.data[i]? = some w ∧
      w.withdrawableEpoch = v.withdrawableEpoch := by
    by_cases electra : .pectra ≤ f
    · exact processRegistryUpdates_withdrawableEpoch_of_assigned electra ok i v old assigned
    · exact WithdrawalKept.registry_exact_early (Nat.lt_of_not_le electra) ok i v old assigned
  rw [new, Option.some.injEq] at found
  subst found
  exact ⟨UInt64.le_of_eq same.symm, .inr same⟩

/-- From Electra, registry updates keep an unassigned exit's withdrawable epoch or set it later. -/
theorem processRegistryUpdates_withdrawableEpoch_of_unassigned_late
    -- A preset, a fork, a configuration, and the states before and after.
    {preset : Preset} {fork : Fork} {config : Config}
    {state after : BeaconState preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The registry updates take `state` to `after`.
    (ok : processRegistryUpdates config state = .ok after)
    -- The position `i` of the registry holds `v`.
    (i : Nat) (v : Validator) (found : state.validators.data[i]? = some v)
    -- The exit epoch of `v` is unset.
    (unassigned : v.exitEpoch = FAR_FUTURE_EPOCH) :
    -- After the updates, the position `i` holds a validator `w`.
    ∃ w : Validator, after.validators.data[i]? = some w ∧
      -- Either it keeps the withdrawable epoch of `v`.
      (w.withdrawableEpoch = v.withdrawableEpoch ∨
        -- Or its withdrawable epoch is above current epoch + seed lookahead + withdrawal delay.
        (getCurrentEpoch state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat +
          config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < w.withdrawableEpoch.toNat) :=
  (WithdrawalKept.registry_unassigned electra ok).2.2 i v found unassigned

/-- From Electra, registry updates keep or set late the withdrawable epoch of an unassigned exit. -/
theorem processRegistryUpdates_withdrawableEpoch_of_unassigned
    -- A preset, a fork, a configuration, and the states before and after.
    {preset : Preset} {fork : Fork} {config : Config}
    {state after : BeaconState preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The registry updates take `state` to `after`.
    (ok : processRegistryUpdates config state = .ok after)
    -- The position `i` of the registry holds `v`.
    (i : Nat) (v : Validator) (found : state.validators.data[i]? = some v)
    -- The exit epoch of `v` is unset.
    (unassigned : v.exitEpoch = FAR_FUTURE_EPOCH) :
    -- After the updates, the position `i` holds a validator `w`.
    ∃ w : Validator, after.validators.data[i]? = some w ∧
      -- Either it keeps the withdrawable epoch of `v`.
      (w.withdrawableEpoch = v.withdrawableEpoch ∨
        -- Or its withdrawable epoch is after the current epoch.
        getCurrentEpoch state < w.withdrawableEpoch) :=
  (processRegistryUpdates_withdrawableEpoch_of_unassigned_late electra ok i v found unassigned).imp
    fun _ ⟨found', moved⟩ => ⟨found', moved.imp id fun late =>
      UInt64.lt_iff_toNat_lt.mpr (by omega)⟩

/-! ## The pending consolidations inside one epoch -/

namespace ConsolidationQueueRise

/-- The queue keeps a list, and each other entry has a source that exits after an epoch.

The invariant of pending consolidations gives that the exit of each source is assigned. -/
def QueueFrom (L : List PendingConsolidation) (e : Epoch) {f : Fork}
    (s : BeaconState preset f) : Prop :=
  ∀ electra : .pectra ≤ f, (∀ c ∈ L, c ∈ (s.pendingConsolidations electra).data.toList) ∧
    ∀ c ∈ (s.pendingConsolidations electra).data.toList, c ∈ L ∨
      ∃ w, s.validators.data[c.sourceIndex.toNat]? = some w ∧ e < w.exitEpoch

/-- The queue only grows inside a block.

Each new entry has a source whose exit is assigned after the current epoch.

The exit is assigned when the entry is queued, so it is part of the step.

It is not read from the invariant, which holds only at the states of a run. -/
def Grows {f : Fork} (s t : BeaconState preset f) : Prop :=
  ∀ electra : .pectra ≤ f,
    (∀ c ∈ (s.pendingConsolidations electra).data.toList,
      c ∈ (t.pendingConsolidations electra).data.toList) ∧
    ∀ c ∈ (t.pendingConsolidations electra).data.toList,
      c ∈ (s.pendingConsolidations electra).data.toList ∨
        ∃ w, t.validators.data[c.sourceIndex.toNat]? = some w ∧
          getCurrentEpoch s < w.exitEpoch ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH

/-- The queue only grows at its end inside a block.

The entries before keep their order.

Each new entry at the end has a source whose exit is assigned after the current epoch.

That source was active at the current epoch.

If that source was in the registry at the start, its exit was unset there.

No source is new twice.
-/
def Appends {f : Fork} (s t : BeaconState preset f) : Prop :=
  ∀ electra : .pectra ≤ f, ∃ added : List PendingConsolidation,
    (t.pendingConsolidations electra).data.toList =
      (s.pendingConsolidations electra).data.toList ++ added ∧
    (∀ c ∈ added, ∃ w, t.validators.data[c.sourceIndex.toNat]? = some w ∧
      getCurrentEpoch s < w.exitEpoch ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        w.activationEpoch ≤ getCurrentEpoch s) ∧
    (∀ c ∈ added, ∀ v, s.validators.data[c.sourceIndex.toNat]? = some v →
      v.exitEpoch = FAR_FUTURE_EPOCH) ∧
    (added.map (·.sourceIndex)).Nodup

/-- An append grows the queue. -/
private theorem Appends.grows {f : Fork} {s t : BeaconState preset f} (appends : Appends s t) :
    Grows s t := by
  intro electra
  obtain ⟨added, queue, new, -⟩ := appends electra
  rw [queue]
  refine ⟨fun c member => List.mem_append_left _ member, fun c member => ?_⟩
  rcases List.mem_append.mp member with old | fresh
  · exact .inl old
  · obtain ⟨w, read, later, assigned, -⟩ := new c fresh
    exact .inr ⟨w, read, later, assigned⟩

/-- A step that keeps the queue appends nothing. -/
private theorem Appends.of_same {f : Fork} {s t : BeaconState preset f}
    (queue : .pectra ≤ f → SamePendingQueue s t) : Appends s t := by
  intro electra
  refine ⟨[], ?_, fun _ member => by simp at member, fun _ member => by simp at member,
    List.nodup_nil⟩
  rw [show t.pendingConsolidations electra = s.pendingConsolidations electra from
    congrFun (queue electra) electra, List.append_nil]

/-- Appends compose: the registry lifecycle keeps each exit that is assigned. -/
private theorem Appends.trans {f : Fork} {s u t : BeaconState preset f}
    (one : Appends s u) (two : Appends u t) (first : RegistryLifecycle s u)
    (life : RegistryLifecycle u t) (slot : u.slot = s.slot) : Appends s t := by
  intro electra
  obtain ⟨added, queue, new, unset, apart⟩ := one electra
  obtain ⟨added', queue', new', unset', apart'⟩ := two electra
  have epoch : getCurrentEpoch u = getCurrentEpoch s := by simp only [getCurrentEpoch, slot]
  refine ⟨added ++ added', by rw [queue', queue, List.append_assoc], fun c member => ?_,
    fun c member v read => ?_, ?_⟩
  · rcases List.mem_append.mp member with old | fresh
    · obtain ⟨w, read, later, assigned, active⟩ := new c old
      obtain ⟨w', read', kept⟩ := life.validators _ w read
      have exit := kept.exitEpoch assigned
      have activation := kept.activationEpoch
        (Internal.assigned_of_active (epoch := getCurrentEpoch s) (by
          simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨active, later⟩))
      exact ⟨w', read', by rw [exit]; exact later, by rw [exit]; exact assigned,
        by rw [activation]; exact active⟩
    · obtain ⟨w, read, later, assigned, active⟩ := new' c fresh
      exact ⟨w, read, epoch ▸ later, assigned, epoch ▸ active⟩
  · rcases List.mem_append.mp member with old | fresh
    · exact unset c old v read
    · -- An exit set at the start would stay set in the middle, where the source has none.
      obtain ⟨v', read', kept⟩ := first.validators _ v read
      exact Classical.byContradiction fun assigned =>
        assigned ((kept.exitEpoch assigned).symm.trans (unset' c fresh v' read'))
  · rw [List.map_append]
    refine List.nodup_append.mpr ⟨apart, apart', fun i one' j two' same => ?_⟩
    obtain ⟨c, old, rfl⟩ := List.mem_map.mp one'
    obtain ⟨c', fresh, rfl⟩ := List.mem_map.mp two'
    -- The earlier source has an exit in the middle; the later one has none there.
    obtain ⟨w, read, -, assigned, -⟩ := new c old
    rw [same] at read
    exact assigned (unset' c' fresh w read)

/-- A block step: the frame, the registry lifecycle and the growth of the queue. -/
def RiseStep {f : Fork} (s t : BeaconState preset f) : Prop :=
  Frame s t ∧ RegistryLifecycle s t ∧ Grows s t

/-- A block step that appends to the queue. -/
private def AppendStep {f : Fork} (s t : BeaconState preset f) : Prop :=
  Frame s t ∧ RegistryLifecycle s t ∧ Appends s t

/-- A step that keeps the queue. -/
private theorem AppendStep.of_same {f : Fork} {s t : BeaconState preset f} (frame : Frame s t)
    (life : RegistryLifecycle s t) (queue : .pectra ≤ f → SamePendingQueue s t) :
    AppendStep s t :=
  ⟨frame, life, Appends.of_same queue⟩

/-- A step that keeps the registry and the queue. -/
private theorem AppendStep.of_data {f : Fork} {s t : BeaconState preset f} (frame : Frame s t)
    (same : t.validators.data = s.validators.data)
    (queue : .pectra ≤ f → SamePendingQueue s t) : AppendStep s t :=
  AppendStep.of_same frame (RegistryLifecycle.of_data same) queue

/-- Every state is a step to itself. -/
private theorem AppendStep.refl {f : Fork} (s : BeaconState preset f) : AppendStep s s :=
  AppendStep.of_data (Frame.refl s) rfl fun _ => rfl

/-- Steps compose. -/
private theorem AppendStep.trans {f : Fork} {s u t : BeaconState preset f}
    (one : AppendStep s u) (two : AppendStep u t) : AppendStep s t :=
  ⟨one.1.trans two.1, one.2.1.trans two.2.1,
    one.2.2.trans two.2.2 one.2.1 two.2.1 one.1.slot⟩

/-- A fold of steps is a step. -/
private theorem AppendStep.fold {f : Fork} {s t : BeaconState preset f} {α ε : Type}
    {step : BeaconState preset f → α → Except ε (BeaconState preset f)} {xs : List α}
    (kept : ∀ a item b, step a item = .ok b → AppendStep a b)
    (ok : xs.foldlM step s = .ok t) : AppendStep s t :=
  foldlM_ok_invariant (AppendStep s)
    (fun _ _ _ prior computed => prior.trans (kept _ _ _ computed)) (AppendStep.refl s) ok

/-! ### The steps of a block that grow the queue

Each step has a frame and a lifecycle, and only a consolidation request grows the queue. -/

section AppendSteps

variable {f : Fork} {s t : BeaconState preset f}

private theorem appendStep_processProposerSlashing {slashing : ProposerSlashing _}
    (ok : processProposerSlashing config checks s slashing = .ok t) : AppendStep s t :=
  AppendStep.of_same (frame_processProposerSlashing ok).toFrame
    (registryLifecycle_processProposerSlashing ok) (fun _ => SamePendingQueue.proposer ok)

private theorem appendStep_processAttesterSlashing {slashing : AttesterSlashing preset f}
    (ok : processAttesterSlashing config checks s slashing = .ok t) : AppendStep s t :=
  AppendStep.of_same (frame_processAttesterSlashing ok).toFrame
    (registryLifecycle_processAttesterSlashing ok) (fun _ => SamePendingQueue.attester ok)

private theorem appendStep_processAttestation {attestation : Attestation preset f} {parent : Slot}
    (ok : processAttestation config checks s parent attestation = .ok t) : AppendStep s t :=
  AppendStep.of_data (frame_processAttestation ok)
    (congrArg (·.data) (processAttestation_registry ok).1)
    (fun electra => SamePendingQueue.attestation electra ok)

private theorem appendStep_processDeposit {before : f < .hegota} {deposit : Deposit}
    (ok : processDeposit config checks before s deposit = .ok t) : AppendStep s t :=
  AppendStep.of_same (frame_processDeposit ok).toFrame (registryLifecycle_processDeposit ok)
    (fun electra => SamePendingQueue.deposit electra ok)

private theorem appendStep_processVoluntaryExit {signed : SignedVoluntaryExit}
    (ok : processVoluntaryExit config checks s signed = .ok t) : AppendStep s t :=
  AppendStep.of_same (frame_processVoluntaryExit ok).toFrame
    (registryLifecycle_processVoluntaryExit ok) (fun _ => SamePendingQueue.voluntary ok)

private theorem appendStep_processBlsToExecutionChange {signed : SignedBLSToExecutionChange}
    (ok : processBlsToExecutionChange config checks s signed = .ok t) : AppendStep s t :=
  AppendStep.of_same (frame_processBlsToExecutionChange ok).toFrame
    (registryLifecycle_processBlsToExecutionChange ok) (fun _ => SamePendingQueue.bls ok)

private theorem appendStep_processDepositRequest {electra : .pectra ≤ f} {request : DepositRequest}
    (ok : processDepositRequest s electra request = .ok t) : AppendStep s t :=
  AppendStep.of_data (frame_processDepositRequest ok).toFrame
    (congrArg (·.data) (validators_processDepositRequest ok))
    (fun _ => SamePendingQueue.depositRequest ok)

private theorem appendStep_processWithdrawalRequest {electra : .pectra ≤ f}
    {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config s electra request = .ok t) : AppendStep s t :=
  AppendStep.of_same (frame_processWithdrawalRequest ok).toFrame
    (registryLifecycle_processWithdrawalRequest ok)
    (fun _ => SamePendingQueue.withdrawalRequest ok)

private theorem appendStep_processVoluntaryExitRequest {pq : .pq ≤ f}
    {request : VoluntaryExitRequest}
    (ok : processVoluntaryExitRequest config s pq request = .ok t) : AppendStep s t :=
  AppendStep.of_same (frame_processVoluntaryExitRequest ok).toFrame
    (registryLifecycle_processVoluntaryExitRequest ok)
    (fun _ => SamePendingQueue.voluntaryExitRequest ok)

end AppendSteps

section RiseQueue

variable {f : Fork} {s t : BeaconState preset f}

/-- A queued consolidation appends one entry, whose source gets an exit after the current epoch. -/
private theorem appends_queueConsolidation
    -- From Electra, a source and a target validator index, and the source validator.
    {electra : .pectra ≤ f}
    {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    -- The withdrawal delay is at least 1.
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The source index reads `source` in the registry.
    (found : s.validators.data[sourceIndex.toNat]? = some source)
    -- The source is active at the current epoch.
    (active : isActiveValidator source (getCurrentEpoch s) = true)
    -- The source has no exit epoch yet.
    (stays : source.exitEpoch = FAR_FUTURE_EPOCH)
    -- Queueing the consolidation takes `s` to `t`.
    (ok : queueConsolidation config s electra sourceIndex source targetIndex = .ok t) :
    -- The step appends entries whose active sources newly exit after the current epoch, each once.
    Appends s t := by
  obtain ⟨churned, written, epoch, withdrawal, -, assigned, later, -, set, validators, pushed⟩ :=
    queueConsolidation_queued delay ok
  intro electra'
  refine ⟨[⟨sourceIndex, targetIndex⟩], pushed, fun c member => ?_, fun c member v read => ?_,
    by simp⟩
  · rw [List.mem_singleton] at member
    subst member
    rw [validators]
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
    exact ⟨_, getValidator_eq_ok_iff.mp (getValidator_setValidator_self set), later, assigned,
      active.1⟩
  · rw [List.mem_singleton] at member
    subst member
    rw [found] at read
    cases read
    exact stays

/-- A consolidation request switches credentials or queues a consolidation. -/
private theorem appendStep_processConsolidationRequest {electra : .pectra ≤ f}
    {request : ConsolidationRequest}
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : processConsolidationRequest config s electra request = .ok t) : AppendStep s t := by
  have frame := (frame_processConsolidationRequest ok).toFrame
  have life := registryLifecycle_processConsolidationRequest ok
  suffices new : Appends s t from ⟨frame, life, new⟩
  clear frame life
  rcases consolidationRequest_cases ok with
    rfl | ⟨_, _, -, switched⟩ | ⟨_, _, _, _, accepted, queued⟩
  · exact Appends.of_same fun _ => rfl
  · exact Appends.of_same fun _ => SamePendingQueue.compounding switched
  · exact appends_queueConsolidation delay accepted.sourceAt accepted.sourceActive
      accepted.sourceStays queued

/-- The requests of the execution layer keep the frame, the lifecycle and the queue. -/
private theorem appendStep_processExecutionRequests {body : BeaconBlockBody preset f}
    {electra : .pectra ≤ f ∧ f < .glamsterdam}
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : processExecutionRequests config s body electra = .ok t) : AppendStep s t := by
  simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at ok
  obtain ⟨_, deposits, _, withdrawals, consolidations⟩ := ok
  exact (AppendStep.fold (fun _ _ _ ok => appendStep_processDepositRequest ok) deposits).trans <|
    (AppendStep.fold (fun _ _ _ ok => appendStep_processWithdrawalRequest ok) withdrawals).trans
      (AppendStep.fold (fun _ _ _ ok => appendStep_processConsolidationRequest delay ok)
        consolidations)

end RiseQueue

section RiseBlock

variable {f : Fork} {s t : BeaconState preset f}

/-- The operations of a block keep the frame, the lifecycle and the queue. -/
private theorem appendStep_processOperations {body : BeaconBlockBody preset f} {parent : Slot}
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : processOperations config checks s body parent = .ok t) :
    AppendStep s t := by
  obtain ⟨_, _, _, proposers, attesters, attested, rest⟩ :=
    processOperations_folds_of AppendStep AppendStep.refl (fun one two => one.trans two)
      (fun ok => appendStep_processDeposit ok) (fun ok => appendStep_processVoluntaryExit ok)
      (fun ok => appendStep_processBlsToExecutionChange ok)
      (fun ok => appendStep_processExecutionRequests delay ok) ok
  exact (AppendStep.fold (fun _ _ _ ok => appendStep_processProposerSlashing ok) proposers).trans <|
    (AppendStep.fold (fun _ _ _ ok => appendStep_processAttesterSlashing ok) attesters).trans <|
    (AppendStep.fold (fun _ _ _ ok => appendStep_processAttestation ok) attested).trans rest

/-- A block keeps the frame and the lifecycle, at every fork.

It appends to the queue of pending consolidations. -/
theorem appendStep_processBlock {engine : ExecutionEngine preset f}
    {block : BeaconBlock preset f}
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : processBlock config checks engine s block = .ok t) :
    Frame s t ∧ RegistryLifecycle s t ∧ Appends s t := by
  obtain ⟨run, rfl⟩ := processBlock_ok ok
  have head : AppendStep s run.input.result :=
    (OperationsInput.of_run run.input).step_of AppendStep AppendStep.refl
      (fun one two => one.trans two)
      (fun _ paid => QueueKept.parentPayload_of AppendStep AppendStep.refl
        (fun one two => one.trans two)
        (fun queue frame validators =>
          AppendStep.of_data frame.toFrame (congrArg (·.data) validators) fun _ => queue.queue)
        (fun ok => appendStep_processWithdrawalRequest ok)
        (fun ok => appendStep_processConsolidationRequest delay ok)
        (fun ok => appendStep_processVoluntaryExitRequest ok) paid)
      (fun headed => by
        have frame := (frame_processBlockHeader headed).toFrame
        obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed
        exact AppendStep.of_data frame rfl fun _ => rfl)
      (fun _ executed => AppendStep.of_data (frame_processBlockExecution executed).toFrame
        (congrArg (·.data) (processBlockExecution_validators executed))
        (fun _ => SamePendingQueue.blockExecution executed))
      (fun revealed => by
        have frame := (frame_processRandao revealed).toFrame
        obtain ⟨_, rfl⟩ := processRandao_eq revealed
        exact AppendStep.of_data frame rfl fun _ => rfl)
      (fun _ voted => by
        obtain ⟨_, _, rest⟩ := processEth1Data_eq voted
        exact AppendStep.of_data (frame_processEth1Data voted).toFrame (by rw [← rest])
          (fun _ => by unfold SamePendingQueue; rw [← rest]))
  -- From Altair to Heze the sync aggregate comes last, and at the other forks nothing.
  have sync : AppendStep run.operated run.result :=
    run.syncedStep_of AppendStep AppendStep.refl fun _ synced => by
      have frame := (frame_processSyncAggregate synced).toFrame
      obtain ⟨balances, rfl⟩ := processSyncAggregate_eq synced
      exact AppendStep.of_data frame rfl fun _ => rfl
  exact head.trans <| (appendStep_processOperations delay run.operatedOk).trans sync

/-- A block keeps the frame and the lifecycle, and its queue only grows, at every fork. -/
theorem riseStep_processBlock {engine : ExecutionEngine preset f}
    {block : BeaconBlock preset f}
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : processBlock config checks engine s block = .ok t) : RiseStep s t :=
  let ⟨frame, life, appends⟩ := appendStep_processBlock delay ok
  ⟨frame, life, appends.grows⟩

/-- A block keeps the lifecycle and appends to the queue. -/
theorem applySignedBlock_appends {engine : ExecutionEngine preset f}
    {signed : SignedBeaconBlock preset f}
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : applySignedBlock config checks engine s signed true = .ok t) :
    RegistryLifecycle s t ∧ Appends s t := by
  obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
  obtain ⟨-, life, appends⟩ := appendStep_processBlock delay run.processedOk
  exact ⟨life, appends⟩

end RiseBlock

end ConsolidationQueueRise

/-! ## The queue at any fork -/

section Queue

variable {f : Fork} {s t : BeaconState preset f}

/-- The pending consolidations of a state, and none before Electra. -/
def DirectSafety.fundingSources {fork : Fork} (s : BeaconState preset fork) :
    List PendingConsolidation :=
  if electra : .pectra ≤ fork then (s.pendingConsolidations electra).data.toList else []

/-- From Electra on, the queue is the list of the pending consolidations. -/
theorem DirectSafety.fundingSources_of_electra (electra : .pectra ≤ f)
    (s : BeaconState preset f) :
    fundingSources s = (s.pendingConsolidations electra).data.toList := by
  simp [fundingSources, electra]

open DirectSafety (fundingSources fundingSources_of_electra)

/-- An epoch stage keeps the queue, unless it is the stage that processes it. -/
theorem EpochStage.Edge.fundingSources_eq {stage : EpochStage}
    (edge : EpochStage.Edge config checks stage s t) (other : stage ≠ .pendingConsolidations) :
    fundingSources t = fundingSources s := by
  have same := edge.samePendingQueue other
  unfold SamePendingQueue at same
  unfold fundingSources
  rw [same]

/-- The stages of an epoch keep the queue when none of them processes it. -/
theorem EpochTrace.fundingSources_eq {stages : List EpochStage}
    (trace : EpochTrace (EpochStage.action config checks) stages s t)
    (other : ∀ k ∈ stages, k ≠ .pendingConsolidations) : fundingSources t = fundingSources s :=
  trace.transport (fun a b => fundingSources b = fundingSources a) (fun _ => rfl)
    (fun one two => two.trans one) fun k member _ _ computed =>
      (EpochStage.action_cases.mp computed).fundingSources_eq (other k member)

/-- The pass of pending consolidations drops the entries it reads from the queue. -/
theorem processPendingConsolidations_fundingSources {electra : .pectra ≤ f}
    (ok : processPendingConsolidations s electra = .ok t) :
    fundingSources t = (fundingSources s).drop ((s.pendingConsolidations electra).data.size -
      (t.pendingConsolidations electra).data.size) := by
  obtain ⟨-, -, read, left, -, leftEq, rfl⟩ := processPendingConsolidations_eq ok
  rw [fundingSources_of_electra electra, fundingSources_of_electra electra]
  show left.data.toList = _
  rw [leftEq, Array.toList_extract, List.extract_eq_take_drop, List.take_of_length_le
    (by simp), Array.size_extract, Nat.min_self]
  -- A pass that reads past the end empties the queue, as a drop of its whole length does.
  by_cases inside : read ≤ (s.pendingConsolidations electra).data.size
  · congr 1
    omega
  · rw [List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le (by simp; omega)]

/-- The upgrades keep the queue: Electra starts it empty, and the later forks carry it. -/
theorem processUpgrades_fundingSources {x y : ForkedBeaconState preset}
    (ok : processUpgrades config checks x = .ok y) :
    fundingSources y.state = fundingSources x.state := by
  refine processUpgrades_induction
    (property := fun z => fundingSources z.state = fundingSources x.state)
    (fun {pre post} held nextOk => ?_) rfl ok
  refine Eq.trans ?_ held
  -- One upgrade keeps the list of the queue, which is empty before Electra.
  have kept := upgradeNext_pending (pre := pre)
    (P := fun {g} (u : BeaconState preset g) =>
      ∀ electra : .pectra ≤ g, (u.pendingConsolidations electra).data.toList =
        fundingSources pre.state)
    (fun _ before electra => absurd electra (Nat.not_le_of_lt before))
    (fun _ before empty electra => by
      simp [empty electra, fundingSources, show ¬ Fork.pectra ≤ pre.fork from
        Nat.not_le_of_lt before])
    (fun electra later _ _ _ _ queue _ held _ =>
      (congrArg Array.toList queue).trans (held electra))
    -- The upgrade to PQ carries the queue too.
    (fun _ _ queue held _ => (congrArg Array.toList queue).trans (held (by decide)))
    (fun electra => (fundingSources_of_electra electra _).symm) nextOk
  unfold fundingSources
  split
  · exact kept ‹_›
  · rename_i notElectra
    simp only [show ¬ Fork.pectra ≤ pre.fork from
      fun electra => notElectra (Nat.le_trans electra (Nat.le_of_lt post.2)), ↓reduceDIte]

end Queue

end EthLib.Consensus
