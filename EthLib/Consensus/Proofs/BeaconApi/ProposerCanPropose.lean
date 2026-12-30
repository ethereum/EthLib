module

public import EthLib.Consensus.Proofs.BeaconApi.ValidatorDataReachable
public import EthLib.Consensus.Proofs.Containers.Block
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalSigners
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HonestHeads
import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
public import EthLib.Consensus.Proofs.HonestAttestations
public import EthLib.Consensus.Proofs.HonestBlockInput
public import EthLib.Consensus.Proofs.HonestProposer
public import EthLib.Consensus.Proofs.Transition.Block
public import EthLib.Consensus.Proofs.Transition.BlockLedger
public import EthLib.Consensus.Proofs.Transition.ForkBoundary
public import EthLib.Consensus.Proofs.Transition.Operations
public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
public import EthLib.Consensus.Proofs.Transition.SyncAggregate
public import EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance
public import EthLib.Consensus.Proofs.Transition.Totality.ChainRun
public import EthLib.Consensus.Proofs.Transition.Totality.Rewards

/-!
# Honest proposer liveness at Fulu

On a mainnet node at Fulu before Gloas, a proposer on duty can always propose on the head.
-/

namespace EthLib.Consensus.ProposerCanPropose


namespace EthLibEth1VoteRoom

open EthLib EthLib.Base EthLib.Consensus EthLib.Cryptography.Bls EthLib.Base.Uint64
  EthLib.Serialization.Ssz

section Steps

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}

/-- The laws that carry a relation through the steps of an epoch, other than the reset of the votes.

On the deposit contract.

They are the frame laws of the library without the law that allows any write of these votes. -/
private structure KeptLaws (R : BeaconState preset fork → BeaconState preset fork → Prop) :
    Prop where
  refl : ∀ state, R state state
  trans : ∀ {first second third}, R first second → R second third → R first third
  -- A validator write at a plain position must relate its states when it meets four conditions.
  setValidatorAt : ∀ {state after : BeaconState preset fork} {position : Nat}
    {validator old : Validator},
    state.setValidatorAt position validator = .ok after →
    getValidatorAt state position = .ok old →
    -- It keeps the BLS key, the leanXMSS key and the VRF root of the old validator.
    validator.SameKeys fork old →
    -- It keeps the slashed flag of the old validator.
    validator.slashed = old.slashed →
    -- Its exit comes no later than its withdrawal, when the exits of the state are ordered.
    (ExitsOrdered state → validator.exitEpoch ≤ validator.withdrawableEpoch) →
    -- Its effective balance is a whole number of increments, when the preset and state are aligned.
    (MaxEffectiveBalancesAligned preset → EffectiveBalancesAligned state →
      validator.effectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0) → R state after
  -- The other laws cover balance changes, exits and record updates.
  increaseBalance : ∀ {state after index delta},
    increaseBalance state index delta = .ok after → R state after
  decreaseBalance : ∀ {state after index delta},
    decreaseBalance state index delta = .ok after → R state after
  initiateValidatorExit : ∀ {config state after index},
    initiateValidatorExit config state index = .ok after → R state after
  inactivityScores : ∀ state scores, R state { state with inactivityScores := scores }
  slashings : ∀ state slashings, R state { state with slashings }
  historicalRoots : ∀ state historicalRoots, R state { state with historicalRoots }
  historicalSummaries : ∀ state summaries, R state { state with historicalSummaries := summaries }
  participationRecords : ∀ state, R state
    { state with previousEpochAttestations := state.currentEpochAttestations
                 currentEpochAttestations := fun _ => ⟨#[], by simp⟩ }
  pendingConsolidations : ∀ state consolidations,
    R state { state with pendingConsolidations := consolidations }
  syncCommittees : ∀ state current next,
    R state { state with currentSyncCommittee := current, nextSyncCommittee := next }
  ptcWindow : ∀ state window, R state { state with ptcWindow := window }
  aggregationWindow : ∀ state window,
    R state { state with aggregationCommitteeWindow := window }
  randaoMixes : ∀ state randaoMixes, R state { state with randaoMixes }
  proposerLookahead : ∀ state lookahead, R state { state with proposerLookahead := lookahead }
  addValidatorToRegistry : ∀ {state after pubkey withdrawalCredentials amount extras},
    addValidatorToRegistry state pubkey withdrawalCredentials amount extras = .ok after →
    depositRegistryKey fork pubkey ∉ validatorKeys state → R state after
  pendingDeposits : ∀ state deposits carried, R state
    { state with pendingDeposits := deposits, depositBalanceToConsume := carried }

/-- Joining the activation queue changes neither the exit nor the withdrawable epoch. -/
private theorem queueForActivation_epochs {validator queued : Validator}
    (computed : queueForActivation state validator = .ok queued) :
    queued.exitEpoch = validator.exitEpoch ∧
      queued.withdrawableEpoch = validator.withdrawableEpoch := by
  obtain ⟨_, rfl, -⟩ := queueForActivation_ok computed
  exact ⟨rfl, rfl⟩

/-- Joining the activation queue keeps the effective balance. -/
private theorem queueForActivation_effectiveBalance {validator queued : Validator}
    (computed : queueForActivation state validator = .ok queued) :
    queued.effectiveBalance = validator.effectiveBalance := by
  obtain ⟨_, rfl, -⟩ := queueForActivation_ok computed
  rfl

/-- Joining the activation queue keeps the public key. -/
private theorem queueForActivation_pubkey {validator queued : Validator}
    (computed : queueForActivation state validator = .ok queued) :
    queued.pubkey = validator.pubkey := by
  obtain ⟨_, rfl, -⟩ := queueForActivation_ok computed
  rfl

namespace KeptLaws

variable {R : BeaconState preset fork → BeaconState preset fork → Prop} (laws : KeptLaws R)

include laws

/-- A fold relates its start to its result when each step relates its input to its output. -/
private theorem foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (frame : ∀ s x s', step s x = .ok s' → R s s') {items : List α}
    (computed : items.foldlM step state = .ok after) : R state after :=
  foldlM_ok_invariant (R state) (fun _ _ _ before ok => laws.trans before (frame _ _ _ ok))
    (laws.refl state) computed

/-- A validator write follows the relation when it meets the four conditions of a write. -/
private theorem setValidator {index : ValidatorIndex} {validator old : Validator}
    -- The write of `validator` at the validator index takes `state` to `after`.
    (set : state.setValidator index validator = .ok after)
    -- The validator it replaces is `old`.
    (found : getValidator state index = .ok old)
    -- The new validator keeps the public key of the old validator.
    (key : validator.pubkey = old.pubkey)
    -- The new validator keeps the slashed flag of the old validator.
    (flag : validator.slashed = old.slashed)
    -- Its exit comes no later than its withdrawal, when the exits of the state are ordered.
    (le : ExitsOrdered state → validator.exitEpoch ≤ validator.withdrawableEpoch)
    -- Its effective balance is a whole number of increments, when the preset and state are aligned.
    (whole : MaxEffectiveBalancesAligned preset → EffectiveBalancesAligned state →
      validator.effectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    -- It keeps the leanXMSS key and the VRF root of the old validator.
    (keysKept : old.KeysAt fork → validator.KeysAt fork := by
      intro keys; simpa only [Validator.KeysAt] using keys) : R state after :=
  laws.setValidatorAt (by rwa [← setValidator_eq_setValidatorAt])
    (by rwa [← getValidator_eq_getValidatorAt]) ⟨key, keysKept⟩ flag le whole

/-- A validator write that keeps the effective balance follows the relation.

It must also keep the public key and the slashed flag.

It must exit no later than it withdraws, when the exits of the state are ordered. -/
private theorem setValidator_of_sameBalance {index : ValidatorIndex} {validator old : Validator}
    -- Premise of the proposal step.
    (set : state.setValidator index validator = .ok after)
    -- Premise of the proposal step.
    (found : getValidator state index = .ok old)
    -- Premise of the proposal step.
    (key : validator.pubkey = old.pubkey) (flag : validator.slashed = old.slashed)
    -- Premise of the proposal step.
    (le : ExitsOrdered state → validator.exitEpoch ≤ validator.withdrawableEpoch)
    -- Premise of the proposal step.
    (balance : validator.effectiveBalance = old.effectiveBalance := by rfl)
    (keysKept : old.KeysAt fork → validator.KeysAt fork := by
      intro keys; simpa only [Validator.KeysAt] using keys) : R state after :=
  laws.setValidator set found key flag le (fun _ holds => by
    rw [balance]
    exact holds old (mem_of_getValidator found)) keysKept

/-- A validator write at a plain position follows the relation when it keeps the balance.

It must keep the public key and the slashed flag of the old validator.

Its exit must come no later than its withdrawal, when the exits of the state are ordered. -/
private theorem setValidatorAt_of_sameBalance {position : Nat} {validator old : Validator}
    -- Premise of the proposal step.
    (set : state.setValidatorAt position validator = .ok after)
    -- Premise of the proposal step.
    (found : getValidatorAt state position = .ok old)
    -- Premise of the proposal step.
    (key : validator.pubkey = old.pubkey) (flag : validator.slashed = old.slashed)
    -- Premise of the proposal step.
    (le : ExitsOrdered state → validator.exitEpoch ≤ validator.withdrawableEpoch)
    -- Premise of the proposal step.
    (balance : validator.effectiveBalance = old.effectiveBalance := by rfl)
    (keysKept : old.KeysAt fork → validator.KeysAt fork := by
      intro keys; simpa only [Validator.KeysAt] using keys) : R state after :=
  laws.setValidatorAt set found ⟨key, keysKept⟩ flag le fun _ holds => by
    rw [balance]
    exact holds old (mem_of_getValidatorAt found)

private theorem processVoluntaryExit {signed : SignedVoluntaryExit}
    (computed : Consensus.processVoluntaryExit config checks state signed = .ok after) :
    R state after :=
  laws.initiateValidatorExit (processVoluntaryExit_initiates computed)

private theorem processBlsToExecutionChange {signed : SignedBLSToExecutionChange}
    (computed : Consensus.processBlsToExecutionChange config checks state signed = .ok after) :
    R state after := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok computed
  have found := run.validatorOk
  have set := run.nextOk
  exact laws.setValidator_of_sameBalance set found rfl rfl fun ordered =>
    ordered run.validator (mem_of_getValidator found)

private theorem applySyncReward {reward proposerReward : Gwei}
    {proposer : Except AccessorError ValidatorIndex} {member : ValidatorIndex × Bool}
    (computed : Consensus.applySyncReward reward proposerReward proposer state member = .ok after) :
    R state after := by
  cases signed : member.2
  · exact laws.decreaseBalance ((applySyncReward_ok_iff_of_unsigned signed).mp computed)
  · obtain ⟨run, rfl⟩ := applySyncReward_ok_of_signed signed computed
    exact laws.trans (laws.increaseBalance run.raisedOk) (laws.increaseBalance run.paidOk)

private theorem processSyncAggregate {altair : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset}
    (computed : Consensus.processSyncAggregate config checks state altair aggregate = .ok after) :
    R state after := by
  obtain ⟨run, rfl⟩ := processSyncAggregate_ok computed
  have folded := run.nextOk
  rw [← Array.foldlM_toList] at folded
  exact laws.foldlM (fun _ _ _ ok => laws.applySyncReward ok) folded

private theorem processVoluntaryExitRequest {pq : .pq ≤ fork} {request : VoluntaryExitRequest}
    (computed : Consensus.processVoluntaryExitRequest config state pq request = .ok after) :
    R state after := by
  rcases voluntaryExitRequest_cases computed with rfl | ⟨_, _, _, exited⟩
  · exact laws.refl _
  · exact laws.initiateValidatorExit exited

private theorem applyPendingDeposit {deposit : PendingDeposit}
    (computed : Consensus.applyPendingDeposit config checks state deposit = .ok after) :
    R state after := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨⟨fresh, -⟩, added⟩
  · exact laws.refl _
  · exact laws.increaseBalance raised
  · exact laws.addValidatorToRegistry added fresh

private theorem applyDepositElectra {electra : .pectra ≤ fork} {pubkey : BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei} {signature : BLSSignature}
    (computed : Consensus.applyDepositElectra config checks state electra pubkey
      withdrawalCredentials amount signature = .ok after) :
    R state after := by
  unfold Consensus.applyDepositElectra at computed
  cases absent : state.validators.data.findIdx?
      (·.pubkey == depositRegistryKey fork pubkey) with
  | none =>
    simp only [absent] at computed
    have fresh : depositRegistryKey fork pubkey ∉ validatorKeys state := by
      simp only [Array.findIdx?_eq_none_iff, beq_eq_false_iff_ne] at absent
      simpa [validatorKeys, List.mem_map] using absent
    simp only [bind_ok_iff] at computed
    obtain ⟨_, _, computed⟩ := computed
    split at computed
    · simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨_, added, pushed⟩ := computed
      obtain ⟨_, rfl⟩ := addPendingDeposit_eq pushed
      exact laws.trans (laws.addValidatorToRegistry added fresh) (laws.pendingDeposits _ _ _)
    · cases computed
      exact laws.refl _
  | some _ =>
    simp only [absent] at computed
    obtain ⟨_, rfl⟩ := addPendingDeposit_eq (liftAccessor_ok.mp computed)
    exact laws.pendingDeposits _ _ _

private theorem applyDeposit {pubkey : BLSPubkey} {withdrawalCredentials : Bytes32}
    {amount : Gwei} {signature : BLSSignature}
    (computed : Consensus.applyDeposit config checks state pubkey withdrawalCredentials amount
      signature = .ok after) :
    R state after := by
  unfold Consensus.applyDeposit at computed
  split at computed
  · exact laws.applyDepositElectra computed
  · exact laws.applyPendingDeposit computed

private theorem applyDeltas {rewards penalties : Array Gwei} {index : Nat}
    (computed : Consensus.applyDeltas rewards penalties state index = .ok after) :
    R state after := by
  simp only [Consensus.applyDeltas, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨_, _, _, _, _, raised, _, _, lowered⟩ := computed
  exact laws.trans (laws.increaseBalance raised) (laws.decreaseBalance lowered)

private theorem applyAllDeltas {deltas : RewardsAndPenalties}
    (computed : Consensus.applyAllDeltas state deltas = .ok after) : R state after :=
  laws.foldlM (fun _ _ _ ok => laws.applyDeltas ok) computed

private theorem processRewardsAndPenalties
    (computed : Consensus.processRewardsAndPenalties config state = .ok after) :
    R state after := by
  unfold Consensus.processRewardsAndPenalties at computed
  split at computed
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ laws.refl _
  split at computed
  · simp only [bind_ok_iff] at computed
    obtain ⟨_, _, _, _, applied⟩ := computed
    exact laws.foldlM (fun _ _ _ ok => laws.applyAllDeltas ok) applied
  · simp only [bind_ok_iff] at computed
    obtain ⟨_, _, applied⟩ := computed
    exact laws.applyAllDeltas applied

private theorem updateRegistryEntry {index : Nat}
    (computed : Consensus.updateRegistryEntry config state index = .ok after) : R state after := by
  simp only [Consensus.updateRegistryEntry, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨validator, found, queued, queuedOk, marked, markedOk, computed⟩ := computed
  obtain ⟨exitSame, withdrawableSame⟩ := queueForActivation_epochs queuedOk
  have flag : queued.slashed = validator.slashed := by
    obtain ⟨_, rfl, -⟩ := queueForActivation_ok queuedOk
    rfl
  have keysKept : validator.KeysAt fork → queued.KeysAt fork := by
    obtain ⟨_, rfl, -⟩ := queueForActivation_ok queuedOk
    exact id
  have set : R state marked := laws.setValidatorAt_of_sameBalance markedOk found
    (queueForActivation_pubkey queuedOk) flag (fun ordered => by
      rw [exitSame, withdrawableSame]
      exact ordered validator (mem_of_getValidatorAt found))
    (balance := queueForActivation_effectiveBalance queuedOk) (keysKept := keysKept)
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, exited⟩ := computed
    exact laws.trans set (laws.initiateValidatorExit exited)
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ set

private theorem activateValidator {index : ValidatorIndex}
    (computed : Consensus.activateValidator state index = .ok after) : R state after := by
  simp only [Consensus.activateValidator, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨validator, found, _, _, set⟩ := computed
  exact laws.setValidator_of_sameBalance set found rfl rfl fun ordered =>
    ordered validator (mem_of_getValidator found)

private theorem updateRegistryEntryElectra {activationEpoch : Epoch} {index : Nat}
    (computed : Consensus.updateRegistryEntryElectra config activationEpoch state index =
      .ok after) :
    R state after := by
  simp only [Consensus.updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨validator, found, computed⟩ := computed
  have kept : ExitsOrdered state → validator.exitEpoch ≤ validator.withdrawableEpoch :=
    fun ordered => ordered validator (mem_of_getValidatorAt found)
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, set⟩ := computed
    exact laws.setValidatorAt_of_sameBalance set found rfl rfl kept
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, exited⟩ := computed
    exact laws.initiateValidatorExit exited
  split at computed
  · rw [liftAccessor_ok] at computed
    exact laws.setValidatorAt_of_sameBalance computed found rfl rfl kept
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ laws.refl _

private theorem processRegistryUpdates
    (computed : Consensus.processRegistryUpdates config state = .ok after) : R state after := by
  by_cases electra : .pectra ≤ fork
  · exact processRegistryUpdates_invariant_of_electra electra (R state)
      (fun _ _ _ _ _ before ok => laws.trans before (laws.updateRegistryEntryElectra ok))
      (laws.refl state) computed
  obtain ⟨updated, _, updatedOk, _, activated⟩ :=
    processRegistryUpdates_ok_of_lt_electra (Nat.lt_of_not_le electra) computed
  exact laws.trans (laws.foldlM (fun _ _ _ ok => laws.updateRegistryEntry ok) updatedOk)
    (laws.foldlM (fun _ _ _ ok => laws.activateValidator ok) activated)

private theorem applySlashingPenalty {total adjusted : Gwei} {index : Nat}
    (computed : Consensus.applySlashingPenalty state total adjusted index = .ok after) :
    R state after := by
  simp only [Consensus.applySlashingPenalty, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨_, _, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff] at computed
    obtain ⟨_, _, computed⟩ := computed
    split at computed
    · simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨_, _, _, _, _, _, lowered⟩ := computed
      exact laws.decreaseBalance lowered
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      exact computed ▸ laws.refl _
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ laws.refl _

private theorem applySlashingPenaltyElectra {perIncrement : Gwei} {index : Nat}
    (computed : Consensus.applySlashingPenaltyElectra state perIncrement index = .ok after) :
    R state after := by
  simp only [Consensus.applySlashingPenaltyElectra, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨_, _, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff] at computed
    obtain ⟨_, _, computed⟩ := computed
    split at computed
    · simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨_, _, _, _, lowered⟩ := computed
      exact laws.decreaseBalance lowered
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      exact computed ▸ laws.refl _
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ laws.refl _

private theorem processSlashings (computed : Consensus.processSlashings state = .ok after) :
    R state after := by
  unfold Consensus.processSlashings at computed
  simp only [bind_ok_iff] at computed
  obtain ⟨_, _, _, _, _, _, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff] at computed
    obtain ⟨_, _, applied⟩ := computed
    exact laws.foldlM (fun _ _ _ ok => laws.applySlashingPenaltyElectra ok) applied
  · exact laws.foldlM (fun _ _ _ ok => laws.applySlashingPenalty ok) computed

private theorem updateEffectiveBalance {index : Nat}
    (computed : Consensus.updateEffectiveBalance state index = .ok after) : R state after := by
  simp only [Consensus.updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨validator, found, _, _, _, updated, set⟩ := computed
  refine laws.setValidatorAt set found ⟨rfl, id⟩ rfl
    (fun ordered => ordered validator (mem_of_getValidatorAt found)) fun maxAligned holds => ?_
  exact updatedEffectiveBalance_aligned (maxEffectiveBalanceAtFork_aligned maxAligned validator)
    (holds validator (mem_of_getValidatorAt found)) updated

private theorem processEffectiveBalanceUpdates
    (computed : Consensus.processEffectiveBalanceUpdates state = .ok after) : R state after := by
  exact Consensus.processEffectiveBalanceUpdates_induction (R state)
    (fun _ _ _ before ok => laws.trans before (laws.updateEffectiveBalance ok)) (laws.refl state)
    computed

private theorem processSlashingsReset (computed : Consensus.processSlashingsReset state = .ok
    after) :
    R state after := by
  obtain ⟨_, _, _, _, rfl⟩ := processSlashingsReset_eq computed
  exact laws.slashings _ _

private theorem processInactivityUpdates {altair : .altair ≤ fork}
    (computed : Consensus.processInactivityUpdates config state altair = .ok after) :
    R state after := by
  rw [processInactivityUpdates_frame computed]
  exact laws.inactivityScores _ _

private theorem passPendingConsolidations {nextEpoch : Epoch}
    {consolidations : List PendingConsolidation} {state : BeaconState preset fork}
    {result : BeaconState preset fork × Nat}
    (computed : Consensus.passPendingConsolidations nextEpoch state consolidations = .ok result) :
    R state result.1 :=
  (passPendingConsolidations_of R laws.refl laws.trans (fun _ => True)
    (fun _ _ _ lowered raised => laws.trans (laws.decreaseBalance lowered)
      (laws.increaseBalance raised)) (fun _ _ => trivial) computed).2

private theorem processPendingConsolidations {electra : .pectra ≤ fork}
    (computed : Consensus.processPendingConsolidations state electra = .ok after) :
    R state after := by
  obtain ⟨-, _, _, _, passed, -, rfl⟩ := processPendingConsolidations_eq computed
  exact laws.trans (laws.passPendingConsolidations passed) (laws.pendingConsolidations _ _)

private theorem processHistoricalSummariesUpdate {capella : .shapella ≤ fork}
    (computed : Consensus.processHistoricalSummariesUpdate state capella = .ok after) :
    R state after := by
  obtain ⟨-, -, summaries⟩ := processHistoricalSummariesUpdate_eq computed
  split at summaries
  · obtain ⟨-, -, -, -, -, kept⟩ := summaries
    rw [← kept]
    exact laws.historicalSummaries _ after.historicalSummaries
  · subst summaries
    exact laws.refl _

private theorem processHistoricalRootsUpdate {before : fork < .shapella}
    (computed : Consensus.processHistoricalRootsUpdate state before = .ok after) :
    R state after := by
  unfold Consensus.processHistoricalRootsUpdate at computed
  simp only [bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨_, _, computed⟩ := computed
  split at computed
  · cases computed
  split at computed
  · simp only [bind_ok_iff, liftSsz_ok, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, _, _, rfl⟩ := computed
    exact (laws.historicalRoots _ _)
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ laws.refl _

private theorem processParticipationRecordUpdates {before : fork < .altair}
    (computed : Consensus.processParticipationRecordUpdates state before = .ok after) :
    R state after := by
  cases computed
  exact (laws.participationRecords _)

private theorem processSyncCommitteeUpdates {altair : .altair ≤ fork ∧ fork < .pq}
    (computed : Consensus.processSyncCommitteeUpdates state altair = .ok after) :
    R state after := by
  simp only [Consensus.processSyncCommitteeUpdates, bind_ok_iff] at computed
  obtain ⟨next, _, computed⟩ := computed
  by_cases first : next % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD = 0
  · simp only [first, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, rfl⟩ := computed
    exact laws.syncCommittees _ _ _
  · simp only [first, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ laws.refl _

private theorem processPtcWindow {gloas : .glamsterdam ≤ fork}
    (computed : Consensus.processPtcWindow config state gloas = .ok after) : R state after := by
  simp only [Consensus.processPtcWindow, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at computed
  obtain ⟨_, _, _, _, rfl⟩ := computed
  exact (laws.ptcWindow _ _)

private theorem processAggregationCommitteeWindow {pq : .pq ≤ fork}
    (computed : Consensus.processAggregationCommitteeWindow config state pq = .ok after) :
    R state after := by
  simp only [Consensus.processAggregationCommitteeWindow, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at computed
  obtain ⟨_, _, rfl⟩ := computed
  exact (laws.aggregationWindow _ _)

private theorem processRandaoMixesReset (computed : Consensus.processRandaoMixesReset state =
    .ok after) :
    R state after := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq computed
  exact (laws.randaoMixes _ _)

private theorem processProposerLookahead {fulu : .fusaka ≤ fork}
    (computed : Consensus.processProposerLookahead state fulu = .ok after) : R state after := by
  simp only [Consensus.processProposerLookahead, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at computed
  obtain ⟨_, _, _, _, rfl⟩ := computed
  exact (laws.proposerLookahead _ _)

private theorem processPendingDeposits {electra : .pectra ≤ fork}
    (computed : Consensus.processPendingDeposits config checks state electra = .ok after) :
    R state after :=
  processPendingDeposits_of R laws.refl laws.trans (fun ok => laws.applyPendingDeposit ok)
    laws.pendingDeposits computed

end KeptLaws

/-! ## Every step but two keeps the votes -/

/-- A step that keeps the votes on the deposit contract. -/
private def VotesKept (s t : BeaconState preset fork) : Prop := t.eth1DataVotes = s.eth1DataVotes

variable {s t : BeaconState preset fork}

private theorem VotesKept.refl (s : BeaconState preset fork) : VotesKept s s := rfl

private theorem VotesKept.trans {u : BeaconState preset fork} (one : VotesKept s u)
    (two : VotesKept u t) : VotesKept s t := Eq.trans two one

private theorem kept_setBalance {index : ValidatorIndex} {balance : Gwei}
    (set : s.setBalance index balance = .ok t) : VotesKept s t := by
  obtain ⟨_, rfl⟩ := setBalance_ok set
  rfl

private theorem kept_increaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance s index delta = .ok t) : VotesKept s t := by
  obtain ⟨_, set⟩ := increaseBalance_ok computed
  exact kept_setBalance set

private theorem kept_decreaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : decreaseBalance s index delta = .ok t) : VotesKept s t := by
  obtain ⟨_, set⟩ := decreaseBalance_ok computed
  exact kept_setBalance set

private theorem kept_setValidatorAt {position : Nat} {validator : Validator}
    (set : s.setValidatorAt position validator = .ok t) : VotesKept s t := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok set
  rfl

private theorem kept_setValidator {index : ValidatorIndex} {validator : Validator}
    (set : s.setValidator index validator = .ok t) : VotesKept s t :=
  kept_setValidatorAt (by rwa [← setValidator_eq_setValidatorAt])

private theorem kept_initiateValidatorExit {index : ValidatorIndex}
    (computed : initiateValidatorExit config s index = .ok t) : VotesKept s t := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok computed
  · exact VotesKept.refl _
  refine VotesKept.trans ?_ (kept_setValidator set)
  unfold exitEpochAndUpdateChurnAtFork at queue
  split at queue
  · obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps queue
    rfl
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at queue
    obtain ⟨_, _, rfl, _⟩ := queue
    rfl

private theorem kept_addValidatorToRegistry {pubkey : BLSPubkey} {withdrawalCredentials : Bytes32}
    {amount : Gwei} {extras : DepositExtras}
    (computed : addValidatorToRegistry s pubkey withdrawalCredentials amount extras = .ok t) :
    VotesKept s t := by
  obtain ⟨_, rfl⟩ := addValidatorToRegistry_ok computed
  rfl

/-- The votes stay under each law. -/
private theorem votesKeptLaws : KeptLaws (@VotesKept preset fork) where
  refl := VotesKept.refl
  trans one two := one.trans two
  setValidatorAt set _ _ _ _ _ := kept_setValidatorAt set
  increaseBalance := kept_increaseBalance
  decreaseBalance := kept_decreaseBalance
  initiateValidatorExit := kept_initiateValidatorExit
  addValidatorToRegistry added _ := kept_addValidatorToRegistry added
  inactivityScores _ _ := rfl
  slashings _ _ := rfl
  randaoMixes _ _ := rfl
  historicalRoots _ _ := rfl
  historicalSummaries _ _ := rfl
  participationRecords _ := rfl
  pendingDeposits _ _ _ := rfl
  pendingConsolidations _ _ := rfl
  syncCommittees _ _ _ := rfl
  proposerLookahead _ _ := rfl
  ptcWindow _ _ := rfl
  aggregationWindow _ _ := rfl

/-! ## The epoch transition -/

/-- Justification keeps the votes and the slot. -/
private theorem kept_justification (computed : processJustificationAndFinalization config s =
    .ok t) :
    VotesKept s t ∧ t.slot = s.slot := by
  obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok computed
  · exact ⟨rfl, rfl⟩
  · have rest := weighJustificationAndFinalization_frame weighed
    exact ⟨by unfold VotesKept; rw [← rest], by rw [← rest]⟩

/-- Every stage of an epoch but the reset of the votes keeps them, and each stage keeps the slot. -/
private theorem kept_stage {stage : EpochStage} (other : stage ≠ .eth1Reset)
    (computed : EpochStage.action config checks stage s = .ok t) :
    VotesKept s t ∧ t.slot = s.slot := by
  have edge := EpochStage.action_cases.mp computed
  by_cases first : stage = .justification
  · subst first
    exact kept_justification edge
  refine ⟨?_, (edge.frame first).slot⟩
  cases stage <;> simp only [EpochStage.Edge] at edge
  case justification => exact absurd rfl first
  case eth1Reset => exact absurd rfl other
  case inactivity =>
    split at edge
    · exact votesKeptLaws.processInactivityUpdates edge
    · exact edge ▸ rfl
  case rewards => exact votesKeptLaws.processRewardsAndPenalties edge
  case registry => exact votesKeptLaws.processRegistryUpdates edge
  case slashings => exact votesKeptLaws.processSlashings edge
  case pendingDeposits =>
    split at edge
    · exact votesKeptLaws.processPendingDeposits edge
    · exact edge ▸ rfl
  case pendingConsolidations =>
    split at edge
    · exact votesKeptLaws.processPendingConsolidations edge
    · exact edge ▸ rfl
  case payments =>
    split at edge
    · simp only [processBuilderPendingPayments, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at edge
      obtain ⟨_, _, rfl⟩ := edge
      rfl
    · exact edge ▸ rfl
  case effectiveBalances => exact votesKeptLaws.processEffectiveBalanceUpdates edge
  case slashingsReset => exact votesKeptLaws.processSlashingsReset edge
  case randaoReset => exact votesKeptLaws.processRandaoMixesReset edge
  case history =>
    split at edge
    · exact votesKeptLaws.processHistoricalSummariesUpdate edge
    · exact votesKeptLaws.processHistoricalRootsUpdate edge
  case participation =>
    split at edge
    · exact edge ▸ rfl
    · exact votesKeptLaws.processParticipationRecordUpdates edge
  case syncCommittees =>
    split at edge
    · exact votesKeptLaws.processSyncCommitteeUpdates edge
    · exact edge ▸ rfl
  case proposerLookahead =>
    split at edge
    · exact votesKeptLaws.processProposerLookahead edge
    · exact edge ▸ rfl
  case ptcWindow =>
    split at edge
    · exact votesKeptLaws.processPtcWindow edge
    · exact edge ▸ rfl
  case aggregationWindow =>
    split at edge
    · exact votesKeptLaws.processAggregationCommitteeWindow edge
    · exact edge ▸ rfl

/-- An epoch transition empties the votes at the end of a voting period, and else keeps them. -/
private theorem epoch_votes (before : fork < .hegota)
    (computed : processEpoch config checks s = .ok t) :
    if (s.slot.toNat / preset.SLOTS_PER_EPOCH.toNat + 1) %
        preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat = 0 then (t.eth1DataVotes before).data.size = 0
      else t.eth1DataVotes = s.eth1DataVotes := by
  have trace := processEpoch_trace computed
  rw [EpochStage.epochStages_eq_cut .eth1Reset] at trace
  obtain ⟨u, head, tail⟩ := EpochTrace.append_iff.mp trace
  have start := head.transport (fun a b => VotesKept a b ∧ b.slot = a.slot)
    (fun _ => ⟨rfl, rfl⟩) (fun one two => ⟨one.1.trans two.1, two.2.trans one.2⟩)
    fun k member a b ok => kept_stage (by rintro rfl; exact absurd member (by decide)) ok
  cases tail with
  | cons reset rest =>
    rename_i v
    have last := rest.transport (fun a b => VotesKept a b) (fun _ => rfl)
      (fun one two => one.trans two)
      fun k member a b ok => (kept_stage (by rintro rfl; exact absurd member (by decide)) ok).1
    have edge := EpochStage.action_cases.mp reset
    simp only [EpochStage.Edge, before, ↓reduceDIte, processEth1DataReset, bind_ok_iff,
      liftAccessor_ok, liftArith, mapError_ok_iff] at edge
    obtain ⟨next, nextOk, edge⟩ := edge
    have nextEpoch : next.toNat = s.slot.toNat / preset.SLOTS_PER_EPOCH.toNat + 1 := by
      rw [(addChecked_ok_iff.mp nextOk).2, getCurrentEpoch_toNat, start.2]
      rfl
    split at edge
    · cases edge
    · split at edge
      · rename_i whole
        have whole := congrArg UInt64.toNat whole
        rw [UInt64.toNat_mod, nextEpoch] at whole
        rw [ite_eq_left (by simpa using whole), show t.eth1DataVotes = _ from last]
        cases edge
        rfl
      · rename_i part
        cases edge
        rw [ite_eq_right fun whole => part (UInt64.toNat_inj.mp (by
          rw [UInt64.toNat_mod, nextEpoch]; simpa using whole))]
        exact start.1.trans last

/-! ## The block transition -/

private theorem kept_slashValidator {slashedIndex : ValidatorIndex}
    {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config s slashedIndex whistleblowerIndex = .ok t) :
    VotesKept s t := by
  obtain ⟨run, done⟩ := slashValidator_ok computed
  have cancelled : VotesKept run.whistleblowerPaid t := by
    rw [done, run.result_writes]
    rfl
  refine (kept_initiateValidatorExit run.exitedOk).trans <|
    ((kept_setValidator run.markedOk).trans ?_).trans <|
    (kept_decreaseBalance run.loweredOk).trans <|
    (kept_increaseBalance run.raisedOk).trans <|
    (kept_increaseBalance run.whistleblowerPaidOk).trans cancelled
  rfl

private theorem kept_processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks s slashing = .ok t) : VotesKept s t := by
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing computed
  refine foldlM_ok_invariant (fun step => VotesKept s step.1)
    (fun step _ next before ok => ?_) (show VotesKept s (s, false).1 from VotesKept.refl s) folded
  obtain ⟨state, slashedAny⟩ := step
  obtain ⟨run, rfl⟩ := slashIfSlashable_steps ok
  exact before.trans (run.result_of slashedAny (VotesKept.refl _) fun _ _ slashed =>
    kept_slashValidator slashed)

private theorem kept_processAttestation {attestation : Attestation preset fork} {parentSlot : Slot}
    (computed : processAttestation config checks s parentSlot attestation = .ok t) :
    VotesKept s t := by
  by_cases altair : Fork.altair ≤ fork
  · rw [processAttestation_of_altair altair] at computed
    obtain ⟨run, rfl⟩ := processAttestationAltair_steps computed
    have last : VotesKept run.raised run.result := by
      rw [run.result_writes]
      rfl
    have flags : ∀ (current : Bool) (participation : EpochParticipation preset fork),
        VotesKept s (setEpochParticipation s current participation) := by
      intro current participation
      rw [setEpochParticipation_eq]
      rfl
    exact (flags _ _).trans ((kept_increaseBalance run.raisedOk).trans last)
  obtain ⟨_, _, _, _, _, recorded, _⟩ :=
    processAttestation_records (Nat.lt_of_not_le altair) computed
  have kept := recordPendingAttestation_ok recorded
  split at kept <;>
  · obtain ⟨_, rest⟩ := kept
    unfold VotesKept
    rw [← rest]

private theorem kept_processDepositRequest {electra : .pectra ≤ fork} {request : DepositRequest}
    (computed : processDepositRequest s electra request = .ok t) : VotesKept s t := by
  obtain ⟨_, rfl⟩ := processDepositRequest_ok computed
  rfl

private theorem kept_processWithdrawalRequest {electra : .pectra ≤ fork} {request :
    WithdrawalRequest}
    (computed : processWithdrawalRequest config s electra request = .ok t) : VotesKept s t := by
  rcases withdrawalRequest_cases computed with
    rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, withdrawn⟩
  · rfl
  · exact kept_initiateValidatorExit exited
  · simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure]
      at withdrawn
    obtain ⟨_, _, _, _, withdrawn⟩ := withdrawn
    split at withdrawn
    · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at withdrawn
      obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := withdrawn
      obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
      rfl
    · cases withdrawn
      rfl

private theorem kept_queueExcessActiveBalance {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (computed : queueExcessActiveBalance s electra index = .ok t) : VotesKept s t := by
  obtain ⟨run, rfl⟩ := queueExcessActiveBalance_steps computed
  by_cases above : preset.MIN_ACTIVATION_BALANCE < run.balance
  · rw [run.result_writes]
    rfl
  · rw [run.result_of_not_lt above]
    rfl

private theorem kept_processConsolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (computed : processConsolidationRequest config s electra request = .ok t) :
    VotesKept s t := by
  rcases consolidationRequest_cases computed with
    rfl | ⟨_, _, _, switched⟩ | ⟨_, _, _, _, _, queued⟩
  · rfl
  · obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps switched
    exact (kept_setValidator run.switchedOk).trans (kept_queueExcessActiveBalance run.queuedOk)
  · obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
    exact VotesKept.trans (u := run.written)
      (VotesKept.trans (u := run.churn.result.1) rfl (kept_setValidator run.writtenOk)) rfl

private theorem kept_processWithdrawals {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (computed : processWithdrawals s capella payload = .ok t) : VotesKept s t := by
  refine processWithdrawals_of VotesKept (VotesKept.refl _) (fun _ applied => ?_) computed
  apply applyExpectedWithdrawals_of_setters VotesKept VotesKept.refl
    (fun one two => one.trans two) ?_ (computed := applied)
  all_goals first
    | exact fun _ _ => rfl
    | intro _ _ _ ok
      obtain ⟨_, ⟨_, _, rfl⟩ | ⟨-, lowered⟩⟩ := applyWithdrawal_cases ok
      · rfl
      · exact kept_decreaseBalance lowered

private theorem kept_processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks s gloas body = .ok t) :
    VotesKept s t := by
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ |
    ⟨-, settled, _, _, _, _, exited, _, _, _, _, settledOk,
      depositsOk, withdrawalsOk, consolidationsOk, buildersOk, exitsOk, _, requestedOk, -, rfl⟩
  · rfl
  have folds {α : Type} {f : BeaconState preset fork → α → Except TransitionError _}
      (each : ∀ a x b, f a x = .ok b → VotesKept a b) {items : List α}
      {a b : BeaconState preset fork} (ok : items.foldlM f a = .ok b) : VotesKept a b :=
    foldlM_ok_rel VotesKept VotesKept.refl (fun one two => one.trans two) each ok
  have paid : VotesKept s settled := by
    unfold VotesKept
    rw [settleParentPayment_eq settledOk]
  have upTo : VotesKept s exited :=
    paid.trans <| (folds (fun _ _ _ ok => kept_processDepositRequest ok) depositsOk).trans <|
    (folds (fun _ _ _ ok => kept_processWithdrawalRequest ok) withdrawalsOk).trans <|
    (folds (fun _ _ _ ok => kept_processConsolidationRequest ok) consolidationsOk).trans <|
    (folds (fun _ _ _ ok => by
      obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok; rfl) buildersOk).trans
    (folds (fun _ _ _ ok => by
      obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok; rfl) exitsOk)
  have last := processParentVoluntaryExits_rel VotesKept VotesKept.refl
    (fun one two => one.trans two)
    (fun ok => votesKeptLaws.processVoluntaryExitRequest ok) requestedOk
  exact Eq.trans last upTo

/-- The operations of a block keep the votes. -/
private theorem kept_processOperations {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    (computed : processOperations config checks s body parentSlot = .ok t) : VotesKept s t := by
  have folds {α : Type} {f : BeaconState preset fork → α → Except TransitionError _}
      (each : ∀ a x b, f a x = .ok b → VotesKept a b) {items : List α}
      {a b : BeaconState preset fork} (ok : items.foldlM f a = .ok b) : VotesKept a b :=
    foldlM_ok_rel VotesKept VotesKept.refl (fun one two => one.trans two) each ok
  obtain ⟨_, _, _, proposers, attesters, attested, rest⟩ :=
    processOperations_folds_of VotesKept VotesKept.refl (fun one two => one.trans two)
      (fun ok => by
        obtain ⟨_, _, _, _, applied⟩ := processDeposit_ok ok
        have deposited := votesKeptLaws.applyDeposit applied
        exact deposited)
      (fun ok => votesKeptLaws.processVoluntaryExit ok)
      (fun ok => votesKeptLaws.processBlsToExecutionChange ok)
      (fun ok => processExecutionRequests_step_of VotesKept VotesKept.refl
        (fun one two => one.trans two) kept_processDepositRequest kept_processWithdrawalRequest
        kept_processConsolidationRequest ok) computed
  exact (folds (fun _ _ _ ok =>
      kept_slashValidator (slashValidator_of_processProposerSlashing ok)) proposers).trans <|
    (folds (fun _ _ _ ok => kept_processAttesterSlashing ok) attesters).trans <|
    (folds (fun _ _ _ ok => kept_processAttestation ok) attested).trans rest

/-- A block adds exactly one vote. -/
private theorem block_votes (before : fork < .hegota) {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine s block = .ok t) :
    (t.eth1DataVotes before).data.size = (s.eth1DataVotes before).data.size + 1 := by
  obtain ⟨run, rfl⟩ := processBlock_ok computed
  have paid : VotesKept s run.input.parented := by
    by_cases gloas : .glamsterdam ≤ fork
    · exact kept_processParentExecutionPayload (run.input.parentedOk gloas)
    · rw [run.input.parentedBefore (Nat.lt_of_not_le gloas)]
      rfl
  have header : VotesKept run.input.parented run.input.headed := by
    obtain ⟨_, _, same⟩ := processBlockHeader_eq run.input.headedOk
    unfold VotesKept
    rw [same]
  have execution : VotesKept run.input.headed run.input.executed := by
    by_cases bellatrix : .bellatrix ≤ fork
    · exact processBlockExecution_of_writes VotesKept (VotesKept.refl _)
        (fun one two => one.trans two) (fun ok => kept_processWithdrawals ok) (fun _ _ => rfl)
        (run.input.executedOk bellatrix)
    · rw [run.input.executedBefore (Nat.lt_of_not_le bellatrix)]
      rfl
  have randao : VotesKept run.input.executed run.input.revealed := by
    obtain ⟨_, same⟩ := processRandao_eq run.input.revealedOk
    unfold VotesKept
    rw [same]
  have start : VotesKept s run.input.revealed :=
    ((paid.trans header).trans execution).trans randao
  have voted := (processEth1Data_eq (run.input.votedOk before)).1
  have synced : VotesKept run.operated run.result :=
    run.syncedStep_of VotesKept VotesKept.refl fun _ ok => votesKeptLaws.processSyncAggregate ok
  have last : VotesKept run.input.voted run.result :=
    (kept_processOperations run.operatedOk).trans synced
  rw [show run.result.eth1DataVotes = _ from last, voted, Array.size_push,
    show run.input.revealed.eth1DataVotes = _ from start]

end Steps

/-! ## The votes along a chain -/

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- An upgrade to a fork before Heze carries the votes over. -/
private theorem upgradeNext_votes {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) (early : pre.fork < .hegota)
    (later : post.val.fork < .hegota) :
    (post.val.state.eth1DataVotes later).data.size = (pre.state.eth1DataVotes early).data.size := by
  obtain ⟨fork, state⟩ := pre
  cases fork
  case phase0 =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain ⟨_, folded, _, rfl⟩ := upgradeToAltair_ok upgraded
    obtain ⟨_, rfl, _⟩ := foldlM_translateAttestation folded
    rfl
  case altair | bellatrix | shapella =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    rfl
  case dencun =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    simp only [upgradeToElectra, bind_ok_iff] at upgraded
    obtain ⟨_, _, _, _, _, _, _, _, _, queued, excess⟩ := upgraded
    have one := foldlM_ok_rel VotesKept VotesKept.refl (fun one two => one.trans two)
      (fun _ _ _ ok => by
        simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
          Except.ok.injEq] at ok
        obtain ⟨_, _, _, -, _, -, _, set₁, _, set₂, rfl⟩ := ok
        have low := kept_setBalance set₁
        have written := kept_setValidator set₂
        exact Eq.trans written low) queued
    have two := foldlM_ok_rel VotesKept VotesKept.refl (fun one two => one.trans two)
      (fun _ _ _ ok => by
        rename_i a index b
        unfold queueCompoundingExcess at ok
        cases found : a.validators.data[index]? with
        | none =>
          simp only [found, pure, Except.pure, Except.ok.injEq] at ok
          exact ok ▸ VotesKept.refl _
        | some validator =>
          simp only [found] at ok
          by_cases compounding : hasCompoundingWithdrawalCredential validator
          · rw [ite_eq_left compounding] at ok
            exact kept_queueExcessActiveBalance (liftAccessor_ok.mp ok)
          · rw [ite_eq_right compounding] at ok
            cases ok
            rfl) excess
    exact congrArg (fun votes => (votes (by decide)).data.size) (one.trans two)
  case pectra =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    simp only [upgradeToFulu, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at upgraded
    obtain ⟨_, _, rfl⟩ := upgraded
    rfl
  case fusaka =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    simp only [upgradeToGloas, onboardBuildersFromPendingDeposits, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq] at upgraded
    obtain ⟨_, _, _, _, ⟨_, _⟩, folded, rfl⟩ := upgraded
    rw [← Array.foldlM_toList] at folded
    have one := foldlM_ok_rel
      (fun a b : BeaconState preset .glamsterdam × Array PendingDeposit => VotesKept a.1 b.1)
      (fun _ => VotesKept.refl _) (fun one two => VotesKept.trans one two)
      (fun a deposit b ok => by
        obtain ⟨a, kept⟩ := a
        unfold onboardDeposit at ok
        dsimp only at ok
        by_cases plain : isBuilderWithdrawalCredential deposit.withdrawalCredentials = false
        · rw [ite_eq_left plain] at ok
          cases ok
          rfl
        rw [ite_eq_right plain] at ok
        cases found : findBuilderByPubkey a (by decide) deposit.pubkey with
        | some index =>
          simp only [found, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
          obtain ⟨_, _, _, _, rfl⟩ := ok
          rfl
        | none =>
          simp only [found, bind_ok_iff] at ok
          obtain ⟨_, _, ok⟩ := ok
          split at ok
          · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
            obtain ⟨_, added, rfl⟩ := ok
            obtain ⟨_, rfl⟩ := addBuilderToRegistry_builders added
            rfl
          · split at ok
            · cases ok
              rfl
            · simp only [bind_ok_iff] at ok
              obtain ⟨_, _, ok⟩ := ok
              split at ok <;>
              · cases ok
                rfl) folded
    exact congrArg (fun votes => (votes (by decide)).data.size) one
  case glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, rfl⟩ := computed
    exact absurd later (Nat.lt_irrefl _)
  case hegota => exact absurd early (Nat.lt_irrefl _)
  all_goals
    simp only [upgradeNext] at computed
    cases computed

/-- At most one vote for each slot of the voting period before the slot of the state, and one more.

Once the slot has its block. -/
private def Room (forked : ForkedBeaconState preset) : Prop :=
  forked.state.latestBlockHeader.slot ≤ forked.state.slot ∧
  ∀ before : forked.fork < .hegota, (forked.state.eth1DataVotes before).data.size ≤
    forked.state.slot.toNat %
        (preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat) +
      if forked.state.latestBlockHeader.slot = forked.state.slot then 1 else 0

/-- One slot, with the upgrades due, keeps the room. -/
private theorem room_slot {forked after : ForkedBeaconState preset}
    (period : preset.EPOCHS_PER_ETH1_VOTING_PERIOD ≠ 0) (slots : preset.SLOTS_PER_EPOCH ≠ 0)
    (room : Room forked) (computed : advanceSlotAcross config checks forked = .ok after) :
    Room after := by
  obtain ⟨moved, -, -, _, -, header⟩ := advanceSlotAcross_cases computed
  have headerSlot : after.state.latestBlockHeader.slot = forked.state.latestBlockHeader.slot := by
    rw [header]
    split <;> rfl
  have below := UInt64.le_iff_toNat_le.mp room.1
  have older : after.state.latestBlockHeader.slot ≠ after.state.slot := fun same => by
    have := congrArg UInt64.toNat same
    rw [headerSlot] at this
    omega
  refine ⟨UInt64.le_iff_toNat_le.mpr (by rw [headerSlot]; omega), fun late => ?_⟩
  rw [ite_eq_right older, moved, Nat.add_zero]
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
  -- The upgrades due at the slot carry the votes.
  have carried : ∃ early : forked.fork < .hegota, (after.state.eth1DataVotes late).data.size =
      (advanced.eth1DataVotes early).data.size := by
    have := processUpgrades_induction (forked := ⟨forked.fork, advanced⟩)
      (property := fun z : ForkedBeaconState preset => ∀ late : z.fork < .hegota,
        ∃ early : forked.fork < .hegota, (z.state.eth1DataVotes late).data.size =
          (advanced.eth1DataVotes early).data.size)
      (fun {pre post} held ok late => by
        have before : pre.fork < .hegota := Nat.lt_trans post.property late
        obtain ⟨early, same⟩ := held before
        exact ⟨early, (upgradeNext_votes ok before late).trans same⟩)
      (fun late => ⟨late, rfl⟩) upgraded
    exact this late
  obtain ⟨early, carried⟩ := carried
  rw [carried]
  have bound := room.2 early
  have one : (if forked.state.latestBlockHeader.slot = forked.state.slot then 1 else 0) ≤ 1 := by
    split <;> omega
  obtain ⟨run, rfl⟩ := advanceSlot_steps advancedOk
  have cached : VotesKept forked.state run.cached := by
    obtain ⟨_, same⟩ := processSlot_ok run.cachedOk
    unfold VotesKept
    rw [same]
  have cachedSlot := (frame_processSlot run.cachedOk).slot
  have slotsPos : 0 < preset.SLOTS_PER_EPOCH.toNat :=
    Nat.pos_of_ne_zero fun zero => slots (UInt64.toNat_inj.mp zero)
  have periodPos : 0 < preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat :=
    Nat.pos_of_ne_zero fun zero => period (UInt64.toNat_inj.mp zero)
  have next := run.next_toNat
  generalize slotIs : forked.state.slot.toNat = n at *
  -- Off the end of a period, the position in the period grows by one.
  have grows : (n + 1) % (preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat *
        preset.SLOTS_PER_EPOCH.toNat) ≠ 0 →
      (n + 1) % (preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat) =
        n % (preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat) + 1 := by
    generalize preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat = p
    intro inside
    rcases Nat.eq_zero_or_pos p with rfl | pos
    · simp only [Nat.mod_zero]
    have split := Nat.div_add_mod n p
    have small := Nat.mod_lt n pos
    generalize n % p = r at *
    generalize n / p = q at *
    subst split
    by_cases last : r + 1 = p
    · exact absurd (by rw [Nat.add_assoc, last, Nat.mul_add_mod, Nat.mod_self]) inside
    · rw [Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  by_cases boundary : run.next % preset.SLOTS_PER_EPOCH = 0
  · have epoch : processEpoch config checks run.cached = .ok run.epoched := by
      rcases processEpochIfLastSlot_cases run.epochedOk with ⟨-, ok⟩ | ⟨off, -⟩
      · exact ok
      · exact absurd boundary off
    have votes := epoch_votes early epoch
    rw [cachedSlot, slotIs] at votes
    split at votes
    · rw [show (run.result.eth1DataVotes early).data.size = 0 from votes]
      exact Nat.zero_le _
    · rename_i inside
      have whole : (n + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 := by
        have := congrArg UInt64.toNat boundary
        rwa [UInt64.toNat_mod, next] at this
      rw [grows fun zero => inside (by
        rw [← Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero whole)]
        obtain ⟨k, multiple⟩ := Nat.dvd_of_mod_eq_zero zero
        rw [multiple, Nat.mul_comm preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat, Nat.mul_assoc,
          Nat.mul_div_cancel_left _ slotsPos, Nat.mul_mod_right])]
      rw [show run.result.eth1DataVotes = _ from votes.trans cached]
      omega
  · have same : run.epoched = run.cached := by
      rcases processEpochIfLastSlot_cases run.epochedOk with ⟨on, -⟩ | ⟨-, same⟩
      · exact absurd on boundary
      · exact same
    rw [grows fun zero => boundary (UInt64.toNat_inj.mp (by
      rw [UInt64.toNat_mod, next]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_mul_left _ _)
        (Nat.dvd_of_mod_eq_zero zero))))]
    rw [show run.result.eth1DataVotes = _ from
      (congrArg BeaconState.eth1DataVotes same).trans cached]
    omega

/-- A block keeps the room. -/
private theorem room_block {fork : Fork} {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {signed : SignedBeaconBlock preset fork}
    {validateResult : Bool} (room : Room ⟨fork, state⟩)
    (computed : applySignedBlock config checks engine state signed validateResult = .ok after) :
    Room ⟨fork, after⟩ := by
  obtain ⟨run, rfl⟩ := applySignedBlock_steps computed
  have processed := run.processedOk
  have slot := processBlock_slot processed
  obtain ⟨_, -, header⟩ := latestBlockHeader_processBlock processed
  have checksOk := processBlock_parentRoot processed
  have atSlot : run.processed.latestBlockHeader.slot = run.processed.slot := by
    rw [header, slot]
    exact checksOk.1
  refine ⟨UInt64.le_iff_toNat_le.mpr (Nat.le_of_eq (congrArg UInt64.toNat atSlot)),
    fun before => ?_⟩
  have old := room.2 before
  have older : state.latestBlockHeader.slot ≠ state.slot := fun same => by
    have newer := checksOk.2.1
    rw [checksOk.1, same] at newer
    exact absurd newer (UInt64.lt_irrefl _)
  dsimp only at old ⊢
  rw [ite_eq_right older] at old
  rw [show run.result = run.processed from rfl, ite_eq_left atSlot, block_votes before processed,
    slot]
  omega

/-- Every chain from a state with the room keeps it. -/
private theorem room_chain {anchor last : ForkedBeaconState preset}
    (period : preset.EPOCHS_PER_ETH1_VOTING_PERIOD ≠ 0) (slots : preset.SLOTS_PER_EPOCH ≠ 0)
    (room : Room anchor) (run : Relation.ReflTransGen (ChainStep config checks) anchor last) :
    Room last := by
  induction run with
  | refl => exact room
  | tail _ step held =>
    cases step with
    | slot ok => exact room_slot period slots held ok
    | block engine signed validateResult ok => exact room_block held ok

/-- **A chain never fills the list of votes on the deposit contract before a block is due.**

The honest block and liveness theorems of the library assume, for each state on which a block is.

Built, that this list has room for one more vote. Here that room is proved for every chain.

Take any run of slots, upgrades and blocks from genesis, or from any anchor whose own votes number.

At most the slots of the period that may have cast one. Then at every state of the run before Heze:
* the votes number at most the slots of the voting period up to the slot of the state, where the.

Slot itself counts only once its block is in;
* so whenever the block of the slot is not in yet, the list has room for its vote, whatever number.

Of slots were empty and whatever upgrades were crossed;
* and then the vote step accepts every block body.

The same holds at the slot of any later proposal, once the empty slots before it are processed. -/
private theorem votes_room {anchor last : ForkedBeaconState preset}
    -- A voting period has at least one slot, and its slots are counted without overflow.
    (period : preset.EPOCHS_PER_ETH1_VOTING_PERIOD ≠ 0) (slots : preset.SLOTS_PER_EPOCH ≠ 0)
    -- Premise of the proposal step.
    (fits : preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The anchor has at most one vote for each slot of its period that may have cast one.
    --
    -- A genesis state has no vote, so it always meets this.
    (few : ∀ before : anchor.fork < .hegota, (anchor.state.eth1DataVotes before).data.size ≤
      anchor.state.slot.toNat %
          (preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat) +
        if anchor.state.latestBlockHeader.slot = anchor.state.slot then 1 else 0)
    -- The latest block of the anchor is not after its slot.
    (header : anchor.state.latestBlockHeader.slot ≤ anchor.state.slot)
    -- Any slots, upgrades and blocks lead from the anchor to `last`.
    (run : Relation.ReflTransGen (ChainStep config checks) anchor last) :
    -- The votes never exceed the slots of the period that may have cast one.
    (∀ before : last.fork < .hegota, (last.state.eth1DataVotes before).data.size ≤
      last.state.slot.toNat %
          (preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat) +
        if last.state.latestBlockHeader.slot = last.state.slot then 1 else 0) ∧
      -- Before the block of the slot, there is room for one more vote, and every vote is accepted.
      (last.state.latestBlockHeader.slot ≠ last.state.slot → ∀ before : last.fork < .hegota,
        (last.state.eth1DataVotes before).data.size <
            preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat ∧
          ∀ body : BeaconBlockBody preset last.fork,
            ∃ voted, processEth1Data before last.state body = .ok voted) ∧
      -- The same holds at any later slot, once the slots up to it are processed.
      ∀ (slot : Slot) (ready : ForkedBeaconState preset),
        processSlotsAcross config checks last slot = .ok ready →
        ∀ before : ready.fork < .hegota,
          (ready.state.eth1DataVotes before).data.size <
              preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat ∧
            ∀ body : BeaconBlockBody preset ready.fork,
              ∃ voted, processEth1Data before ready.state body = .ok voted := by
  have positive : 0 < preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat :=
    Nat.mul_pos (Nat.pos_of_ne_zero fun zero => period (UInt64.toNat_inj.mp zero))
      (Nat.pos_of_ne_zero fun zero => slots (UInt64.toNat_inj.mp zero))
  have start : Room anchor := ⟨header, few⟩
  -- With the room, a state whose slot has no block yet accepts one more vote.
  have accepts : ∀ {state : ForkedBeaconState preset}, Room state →
      state.state.latestBlockHeader.slot ≠ state.state.slot → ∀ before : state.fork < .hegota,
        (state.state.eth1DataVotes before).data.size <
            preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat ∧
          ∀ body : BeaconBlockBody preset state.fork,
            ∃ voted, processEth1Data before state.state body = .ok voted := by
    intro state room open_ before
    have bound := room.2 before
    rw [ite_eq_right open_] at bound
    have free := Nat.lt_of_le_of_lt bound (Nat.mod_lt _ positive)
    refine ⟨free, fun body => ?_⟩
    have pushed : ((state.state.eth1DataVotes before).data.push (body.eth1Data before)).size ≤
        preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat := by
      rw [Array.size_push]
      exact free
    have product : mulChecked preset.EPOCHS_PER_ETH1_VOTING_PERIOD preset.SLOTS_PER_EPOCH =
        .ok (preset.EPOCHS_PER_ETH1_VOTING_PERIOD * preset.SLOTS_PER_EPOCH) :=
      mulChecked_ok_iff.mpr ⟨fits, by rw [UInt64.toNat_mul]; omega⟩
    simp only [processEth1Data, pushed, ↓reduceDIte, liftAccessor, liftArith, product,
      Except.mapError, bind, Except.bind]
    split <;> exact ⟨_, rfl⟩
  have room := room_chain period slots start run
  refine ⟨room.2, accepts room, fun slot ready computed => ?_⟩
  obtain ⟨later, advanced⟩ := processSlotsAcross_ok_iff.mp computed
  have readyRoom := room_chain period slots room (advanceSlotsAcross_chainSteps advanced)
  refine accepts readyRoom ?_
  -- The slots up to a later slot keep the slot of the latest block, which is then earlier.
  have kept := relation_of_advanceSlotsAcross
    (fun a b : ForkedBeaconState preset =>
      b.state.latestBlockHeader.slot = a.state.latestBlockHeader.slot ∧
        a.state.slot.toNat ≤ b.state.slot.toNat)
    (fun _ => ⟨rfl, Nat.le_refl _⟩)
    (fun one two => ⟨two.1.trans one.1, Nat.le_trans one.2 two.2⟩)
    (fun ok => by
      obtain ⟨moved, -, -, _, -, header⟩ := advanceSlotAcross_cases ok
      refine ⟨?_, by omega⟩
      rw [header]
      split <;> rfl) advanced
  have reached := (processSlotsAcross_slot computed).2
  intro same
  rw [kept.1, reached] at same
  exact absurd (UInt64.le_iff_toNat_le.mp room.1)
    (Nat.not_le.mpr (by rw [same]; exact UInt64.lt_iff_toNat_lt.mp later))

end EthLibEth1VoteRoom

namespace NodeCatchesUp

namespace ValidatorCanVote

open EthLib EthLib.Consensus Base Uint64 Serialization.Ssz Cryptography Cryptography.Bls
  Cryptography.Xmss

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset}

/-- The second state follows the first and keeps its committees and its signing context. -/
private structure Kept (first second : BeaconState preset fork) : Prop where
  run : RunKept first second
  signing : SigningContextKept first second

private theorem Kept.refl (state : BeaconState preset fork) : Kept state state :=
  ⟨RunKept.refl _, SigningContextKept.refl _⟩

private theorem Kept.trans {a b c : BeaconState preset fork} (one : Kept a b) (two : Kept b c) :
    Kept a c := ⟨one.run.trans two.run, one.signing.trans two.signing⟩

end ValidatorCanVote

section

open EthLib EthLib.Consensus Base Uint64 Serialization.Ssz ValidatorCanVote

variable {preset : Preset} {fork : Fork} {config : Config}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset}

end

section

open EthLib EthLib.Consensus Base Uint64 Models Models.Ffg Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset}

end

section

open EthLib EthLib.Consensus Base Uint64 Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset}

end

section

open EthLib EthLib.Consensus Base Uint64 Serialization.Ssz ValidatorCanVote

variable {preset : Preset} {fork : Fork} {config : Config}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset}

/-- What the votes of a block leave as it was, and the checkpoint states they never drop. -/
private structure Grown (store after : Store preset) : Prop where
  blocks : after.blocks = store.blocks
  states : after.blockStates = store.blockStates
  clock : after.getCurrentSlot config = store.getCurrentSlot config
  justified : after.justifiedCheckpoint = store.justifiedCheckpoint
  finalized : after.finalizedCheckpoint = store.finalizedCheckpoint
  kept : ∀ {c : Checkpoint} {state : ForkedBeaconState preset},
    store.checkpointState c = .ok state → after.checkpointState c = .ok state

private theorem Grown.refl (store : Store preset) : Grown (config := config) store store :=
  ⟨rfl, rfl, rfl, rfl, rfl, id⟩

private theorem Grown.trans {a b c : Store preset} (one : Grown (config := config) a b)
    (two : Grown (config := config) b c) : Grown (config := config) a c :=
  ⟨two.blocks.trans one.blocks, two.states.trans one.states, two.clock.trans one.clock,
    two.justified.trans one.justified, two.finalized.trans one.finalized,
    fun h => two.kept (one.kept h)⟩

end

namespace NodeKeepsBlock

section Tip

open EthLib EthLib.Consensus Base Uint64

variable {preset : Preset} {fork : Fork} {state : BeaconState preset fork} {config : Config}

private theorem bind_exists_ok {ε α β : Type} {x : Except ε α} {g : α → Except ε β}
    (first : ∃ a, x = .ok a) (rest : ∀ a, x = .ok a → ∃ b, g a = .ok b) :
    ∃ b, x >>= g = .ok b := by
  obtain ⟨a, rfl⟩ := first
  exact rest a rfl

private theorem liftMul_exists_ok {a b : UInt64} (fits : a.toNat * b.toNat < 2 ^ 64) :
    ∃ c, liftAccessor (liftArith (mulChecked a b)) = .ok c :=
  ⟨a * b, by rw [mulChecked_of_lt fits]; rfl⟩

private theorem toNat_of_liftMul {a b c : UInt64}
    (computed : liftAccessor (liftArith (mulChecked a b)) = .ok c) :
    c.toNat = a.toNat * b.toNat := by
  simp only [liftAccessor, liftArith, mapError_ok_iff] at computed
  exact (mulChecked_ok_iff.mp computed).2

private theorem justifyCheckpoint_exists_ok {epoch : Epoch} {justified : Bool}
    (rooted : justified = true → ∃ root, getBlockRoot state epoch = .ok root)
    (checkpoint : Checkpoint) :
    ∃ result, justifyCheckpoint state justified epoch checkpoint = .ok result := by
  unfold justifyCheckpoint
  cases justified
  · exact ⟨checkpoint, rfl⟩
  · obtain ⟨root, read⟩ := rooted rfl
    exact ⟨⟨epoch, root⟩, by simp [read, liftAccessor, Except.mapError, bind, Except.bind,
      pure, Except.pure]⟩

private theorem finalizes_exists_ok {source gap : Epoch}
    (fits : source.toNat + gap.toNat < 2 ^ 64) (justified : Bool) (currentEpoch : Epoch) :
    ∃ result, finalizes justified source gap currentEpoch = .ok result := by
  unfold finalizes
  cases justified
  · exact ⟨false, rfl⟩
  · exact ⟨source + gap == currentEpoch, by simp [addChecked_of_lt fits, liftArith, liftAccessor,
      Except.mapError, bind, Except.bind, pure, Except.pure]⟩

/-- Weighing succeeds when the root of the current epoch is read only once its votes pass. -/
private theorem weigh_exists_ok {total previous current : Gwei}
    -- Premise of the proposal step.
    (previousRoot : ∃ root, getBlockRoot state (getPreviousEpoch state) = .ok root)
    -- Premise of the proposal step.
    (currentRoot : 2 * total.toNat ≤ 3 * current.toNat →
      ∃ root, getBlockRoot state (getCurrentEpoch state) = .ok root)
    -- Premise of the proposal step.
    (totalFits : total.toNat * 2 < 2 ^ 64) (previousFits : previous.toNat * 3 < 2 ^ 64)
    -- Premise of the proposal step.
    (currentFits : current.toNat * 3 < 2 ^ 64)
    -- Premise of the proposal step.
    (oldPrevious : state.previousJustifiedCheckpoint.epoch.toNat + 3 < 2 ^ 64)
    -- Premise of the proposal step.
    (oldCurrent : state.currentJustifiedCheckpoint.epoch.toNat + 2 < 2 ^ 64) :
    -- Resulting proposal invariant.
    ∃ after, weighJustificationAndFinalization state total previous current = .ok after := by
  unfold weighJustificationAndFinalization
  dsimp only
  refine bind_exists_ok (liftMul_exists_ok previousFits) fun _ _ => ?_
  refine bind_exists_ok (liftMul_exists_ok totalFits) fun threshold thresholdOk => ?_
  refine bind_exists_ok (justifyCheckpoint_exists_ok (fun _ => previousRoot) _) fun _ _ => ?_
  refine bind_exists_ok (liftMul_exists_ok currentFits) fun weight weightOk => ?_
  refine bind_exists_ok (justifyCheckpoint_exists_ok (fun passed => currentRoot ?_) _)
    fun _ _ => ?_
  · have le := UInt64.le_iff_toNat_le.mp (of_decide_eq_true passed)
    have one := toNat_of_liftMul thresholdOk
    have two := toNat_of_liftMul weightOk
    have three : (3 : UInt64).toNat = 3 := rfl
    have double : (2 : UInt64).toNat = 2 := rfl
    rw [three] at two
    rw [double] at one
    omega
  refine bind_exists_ok (finalizes_exists_ok oldPrevious _ _) fun _ _ => ?_
  refine bind_exists_ok (finalizes_exists_ok (by simp; omega) _ _) fun _ _ => ?_
  refine bind_exists_ok (finalizes_exists_ok oldCurrent _ _) fun _ _ => ?_
  refine bind_exists_ok (finalizes_exists_ok (by simp; omega) _ _) fun _ _ => ?_
  exact ⟨_, rfl⟩

/-- Justification and finalization succeed at every slot of an epoch, the first one included. -/
private theorem pulled_exists_ok (altair : .altair ≤ fork)
    -- Premise of the proposal step.
    (reach : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- Premise of the proposal step.
    (epochSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- Premise of the proposal step.
    (room : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    (within : state.RegistryWithinLimit) (ordered : CheckpointsOrdered state)
    (settled : JustifiedSettled state)
    -- Premise of the proposal step.
    (summed : 3 * (preset.EFFECTIVE_BALANCE_INCREMENT.toNat + effectiveBalanceSum state) < 2 ^ 64)
    (sized : ParticipationMatches state)
    -- Each target flag of the state comes from some vote for the link of its epoch.
    (voted : TargetFlagsVoted Set.univ state)
    -- The active stake is more than one and a half increments.
    (large : ∀ total, getTotalActiveBalance state = .ok total →
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 * total.toNat) :
    -- Resulting proposal invariant.
    ∃ after, processJustificationAndFinalization config state = .ok after := by
  by_cases early : getCurrentEpoch state ≤ GENESIS_EPOCH + 1
  · exact ⟨state, processJustificationAndFinalization_early_altair altair early⟩
  have currentNat := getCurrentEpoch_toNat state
  have previousNat := getPreviousEpoch_toNat state
  have late : 1 < (getCurrentEpoch state).toNat := by
    have : ¬ (getCurrentEpoch state).toNat ≤ 1 := fun le =>
      early (UInt64.le_iff_toNat_le.mpr (by simpa [GENESIS_EPOCH] using le))
    omega
  have split := Nat.div_add_mod state.slot.toNat preset.SLOTS_PER_EPOCH.toNat
  have rest := Nat.mod_lt state.slot.toNat (by omega : 0 < preset.SLOTS_PER_EPOCH.toNat)
  rw [← currentNat, Nat.mul_comm] at split
  have start : (getPreviousEpoch state).toNat * preset.SLOTS_PER_EPOCH.toNat +
      preset.SLOTS_PER_EPOCH.toNat =
        (getCurrentEpoch state).toNat * preset.SLOTS_PER_EPOCH.toNat := by
    rw [previousNat, ← Nat.succ_mul]
    congr 1
    omega
  have previousRoot : ∃ root, getBlockRoot state (getPreviousEpoch state) = .ok root :=
    getBlockRoot_exists (by omega) (by omega) (by omega)
  have fitsSum : effectiveBalanceSum state < 2 ^ 64 := by omega
  have capped : max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum state) ≤
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat + effectiveBalanceSum state :=
    Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
  obtain ⟨total, totalOk, -, totalHigh⟩ := getTotalActiveBalance_exists_ok within fitsSum
  have totalLe : total.toNat ≤ preset.EFFECTIVE_BALANCE_INCREMENT.toNat +
      effectiveBalanceSum state := by
    rcases totalHigh with rfl | le <;> omega
  have epochs : state.previousJustifiedCheckpoint.epoch.toNat + 3 < 2 ^ 64 ∧
      state.currentJustifiedCheckpoint.epoch.toNat + 2 < 2 ^ 64 := by
    have half := Nat.div_le_div_left (a := state.slot.toNat) epochSlots (by decide)
    have slotLt := state.slot.toNat_lt_size
    have previous := getPreviousEpoch_le state
    have orderedNat := ordered.2
    simp only [JustifiedSettled, UInt64.le_iff_toNat_le, UInt64.size] at *
    omega
  unfold processJustificationAndFinalization
  simp only [altair, ↓reduceDIte]
  unfold processJustificationAndFinalizationAltair
  simp only [early, ↓reduceIte]
  obtain ⟨previous, previousOk, previousIn⟩ := getUnslashedParticipatingIndices_exists_ok
    within altair TIMELY_TARGET_FLAG_INDEX (by decide) (.inl rfl) sized
  obtain ⟨current, currentOk, currentIn⟩ := getUnslashedParticipatingIndices_exists_ok
    within altair TIMELY_TARGET_FLAG_INDEX (by decide) (.inr rfl) sized
  obtain ⟨previousBalance, previousBalanceOk, previousLe⟩ :=
    getTotalBalance_exists_ok previousIn fitsSum
  obtain ⟨currentBalance, currentBalanceOk, currentLe⟩ :=
    getTotalBalance_exists_ok currentIn fitsSum
  -- Without a vote for the current target its balance is one increment, and the test fails.
  have currentRoot : 2 * total.toNat ≤ 3 * currentBalance.toNat →
      ∃ root, getBlockRoot state (getCurrentEpoch state) = .ok root := by
    intro passed
    cases current with
    | nil =>
      have value := (getTotalBalance_ok_iff_stake.mp currentBalanceOk).2.2
      have := large total totalOk
      simp [EthLib.Consensus.Models.stake] at value
      omega
    | cons index others =>
      obtain ⟨-, -, flags, read, set⟩ :=
        mem_getUnslashedParticipatingIndices currentOk index List.mem_cons_self
      obtain ⟨vote, -, -, epoch, -, root⟩ := voted altair true index.toNat
        ⟨flags, by simpa [recentParticipation] using read, set⟩
      simp only [↓reduceIte] at epoch
      rw [epoch] at root
      exact ⟨_, root⟩
  obtain ⟨after, weighOk⟩ := weigh_exists_ok previousRoot currentRoot (by omega)
    (previous := previousBalance) (by omega) (by omega) epochs.1 epochs.2
  exact ⟨after, bind_ok_iff.mpr ⟨_, liftAccessor_ok.mpr previousOk,
    bind_ok_iff.mpr ⟨_, liftAccessor_ok.mpr currentOk,
    bind_ok_iff.mpr ⟨_, liftAccessor_ok.mpr totalOk,
    bind_ok_iff.mpr ⟨_, liftAccessor_ok.mpr previousBalanceOk,
    bind_ok_iff.mpr ⟨_, liftAccessor_ok.mpr currentBalanceOk, weighOk⟩⟩⟩⟩⟩⟩

end Tip

section Steps

open EthLib EthLib.Consensus Base Uint64 Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config}

/-- After the checks of a block, the rest of its handler needs only a head and these reads. -/
private theorem addBlock_of_head {checks : SignatureChecks} {sources : BlockSources preset fork}
    -- Premise of the proposal step.
    {store : Store preset} (before : fork < .glamsterdam)
    {signed : SignedBeaconBlock preset fork} {root : Root} {state pulled : BeaconState preset fork}
    -- Premise of the proposal step.
    (valid : store.validateOnBlock config checks sources signed root = .ok state)
    {current start dependent : Slot} {due : UInt64}
    -- Premise of the proposal step.
    (currentOk : store.getCurrentSlot config = .ok current)
    -- Premise of the proposal step.
    (startOk : computeTimeAtSlotMs config store.genesisTimeMs current = .ok start)
    -- Premise of the proposal step.
    (dueOk : getAttestationDueMs config fork = .ok due)
    {head : ForkChoiceNode}
    -- Premise of the proposal step.
    (headOk : store.getHead config
      (config.consensusForkAtEpoch (computeEpochAtSlot preset current)) = .ok head)
    -- Premise of the proposal step.
    (dependentOk : computeShufflingDependentSlot preset (computeEpochAtSlot preset current) =
      .ok dependent)
    -- Premise of the proposal step.
    (walks : ∀ s : Store preset, s.blocks = store.blocks.insert root ⟨fork, signed.message⟩ →
      ∀ (r : Root) b, s.blocks[r]? = some b →
        ∃ a, s.getAncestor fork ⟨r, .pending⟩ dependent = .ok a)
    -- Premise of the proposal step.
    (pulledOk : processJustificationAndFinalization config state = .ok pulled) :
    -- Resulting proposal invariant.
    ∃ after, store.addBlock config checks sources signed root = .ok after := by
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  have epochOk : store.getCurrentStoreEpoch config = .ok (computeEpochAtSlot preset current) := by
    simp [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
  let added : Store preset := { store with
    blocks := store.blocks.insert root ⟨fork, signed.message⟩
    blockStates := store.blockStates.insert root ⟨fork, state⟩ }
  have votes : added.recordBlockPtcVotes config checks signed root state = .ok added := by
    simp [Store.recordBlockPtcVotes, notGloas, pure, Except.pure]
  have recordOk : ∃ timely, added.recordBlockTimeliness config fork root =
      .ok { added with blockTimeliness := added.blockTimeliness.insert root timely } := by
    have cur : added.getCurrentSlot config = .ok current := currentOk
    have own : added.block root = .ok ⟨fork, signed.message⟩ := by
      simp [Store.block, added, pure, Except.pure]
    have st : computeTimeAtSlotMs config added.genesisTimeMs current = .ok start := startOk
    simp only [Store.recordBlockTimeliness, Store.getTimeIntoSlotMs, own, cur, st, dueOk, notGloas,
      bind, Except.bind, pure, Except.pure, Except.mapError, ↓reduceIte]
    exact ⟨_, rfl⟩
  obtain ⟨timely, recordOk⟩ := recordOk
  let recorded : Store preset :=
    { added with blockTimeliness := added.blockTimeliness.insert root timely }
  have boostOk : ∃ boost, recorded.updateProposerBoostRoot config fork head.root root =
      .ok { recorded with proposerBoostRoot := boost } := by
    have ep : recorded.getCurrentStoreEpoch config = .ok (computeEpochAtSlot preset current) :=
      epochOk
    have time : recorded.blockTimeliness[root]? = some timely := by simp [recorded]
    obtain ⟨hb, headHeld⟩ := Store.getHead_known headOk
    have headIn : ∃ b, recorded.blocks[head.root]? = some b := by
      change ∃ b, (store.blocks.insert root ⟨fork, signed.message⟩)[head.root]? = some b
      rw [getElem?_insert_root]
      split
      · exact ⟨_, rfl⟩
      · exact ⟨hb, headHeld⟩
    have ownIn : recorded.blocks[root]? = some ⟨fork, signed.message⟩ := by
      simp [recorded, added]
    obtain ⟨b, headIn⟩ := headIn
    obtain ⟨a, aOk⟩ := walks recorded rfl _ _ headIn
    obtain ⟨c, cOk⟩ := walks recorded rfl _ _ ownIn
    have one : recorded.getShufflingDependentRoot fork head.root
        (computeEpochAtSlot preset current) = .ok a.root := by
      simp [Store.getShufflingDependentRoot, dependentOk, aOk, bind, Except.bind, pure,
        Except.pure, Except.mapError]
    have two : recorded.getShufflingDependentRoot fork root
        (computeEpochAtSlot preset current) = .ok c.root := by
      simp [Store.getShufflingDependentRoot, dependentOk, cOk, bind, Except.bind, pure,
        Except.pure, Except.mapError]
    unfold Store.updateProposerBoostRoot
    simp only [time, ep, one, two, bind, Except.bind, pure, Except.pure]
    split
    · exact ⟨root, rfl⟩
    · exact ⟨recorded.proposerBoostRoot, rfl⟩
  obtain ⟨boost, boostOk⟩ := boostOk
  let boosted : Store preset := { recorded with proposerBoostRoot := boost }
  have tipOk : ∃ after, (boosted.updateCheckpoints state.currentJustifiedCheckpoint
      state.finalizedCheckpoint).computePulledUpTip config fork root = .ok after := by
    let moved := boosted.updateCheckpoints state.currentJustifiedCheckpoint
      state.finalizedCheckpoint
    have held : moved.blockState fork root = .ok state := by
      apply Store.blockState_ok_iff.mpr
      change (boosted.updateCheckpoints _ _).blockStates[root]? = _
      rw [Store.updateCheckpoints_blockStates]
      simp [boosted, recorded, added]
    have known : moved.blocks[root]? = some ⟨fork, signed.message⟩ := by
      change (boosted.updateCheckpoints _ _).blocks[root]? = _
      rw [Store.updateCheckpoints_blocks]
      simp [boosted, recorded, added]
    have clock : moved.genesisTimeMs = store.genesisTimeMs ∧ moved.timeMs = store.timeMs :=
      ⟨Store.updateCheckpoints_genesisTimeMs .., Store.updateCheckpoints_timeMs ..⟩
    change ∃ after, moved.computePulledUpTip config fork root = .ok after
    unfold Store.computePulledUpTip
    simp only [held, pulledOk, bind, Except.bind, Except.mapError]
    generalize up : Store.updateUnrealizedCheckpoints _ _ _ = s
    have upBlocks : s.blocks[root]? = some ⟨fork, signed.message⟩ := by
      rw [← up, Store.updateUnrealizedCheckpoints_eq]; exact known
    have upEpoch : s.getCurrentStoreEpoch config = .ok (computeEpochAtSlot preset current) := by
      have same : s.genesisTimeMs = store.genesisTimeMs ∧ s.timeMs = store.timeMs := by
        rw [← up, Store.updateUnrealizedCheckpoints_eq]; exact clock
      rw [← epochOk]
      simp only [Store.getCurrentStoreEpoch, Store.getCurrentSlot, same]
    simp only [Store.block, upBlocks, upEpoch, pure, Except.pure]
    split <;> exact ⟨_, rfl⟩
  obtain ⟨after, tipOk⟩ := tipOk
  refine ⟨after, ?_⟩
  exact bind_ok_iff.mpr ⟨state, valid, bind_ok_iff.mpr ⟨_, epochOk, bind_ok_iff.mpr ⟨head, headOk,
    bind_ok_iff.mpr ⟨added, votes, bind_ok_iff.mpr ⟨recorded, recordOk,
      bind_ok_iff.mpr ⟨boosted, boostOk, tipOk⟩⟩⟩⟩⟩⟩

/-- The start of the current slot fits in 64 bits. -/
private theorem slotStart_exists {genesis time : UInt64} {slot : Slot}
    (read : computeSlotAtTimeMs config genesis time = .ok slot) :
    ∃ start, computeTimeAtSlotMs config genesis slot = .ok start := by
  have low := (computeSlotAtTimeMs_ok_iff.mp read).1
  have := time.toNat_lt
  have fits : slot.toNat * config.SLOT_DURATION_MS.toNat < 2 ^ 64 := by omega
  refine ⟨genesis + slot * config.SLOT_DURATION_MS, ?_⟩
  have product : (slot * config.SLOT_DURATION_MS).toNat =
      slot.toNat * config.SLOT_DURATION_MS.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt fits]
  unfold computeTimeAtSlotMs
  refine bind_ok_iff.mpr ⟨_, mulChecked_ok_iff.mpr ⟨fits, product⟩, ?_⟩
  exact addChecked_of_lt (by rw [product]; omega)

end Steps

section Store

open EthLib EthLib.Consensus EthLib.Base EthLib.Base.Uint64 EthLib.Consensus.Models

/-!
# The empty slots succeed on the states of a store

The states that a store holds are the ends of chains of blocks from its anchor state.

So the bounds of a chain hold at each of them, and the slots up to the current slot succeed.
-/

variable {preset : Preset} {fork : Fork} {config : Config}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset}

/-! ## The viable nodes -/

/-- A monadic flat map succeeds when it succeeds on each element. -/
private theorem flatMapM_exists_ok {α β ε : Type} {f : α → Except ε (List β)} :
    ∀ {xs : List α}, (∀ x ∈ xs, ∃ ys, f x = .ok ys) → ∃ ys, xs.flatMapM f = .ok ys
  | [], _ => ⟨[], rfl⟩
  | x :: xs, each => by
    obtain ⟨first, firstOk⟩ := each x List.mem_cons_self
    obtain ⟨rest, restOk⟩ :=
      flatMapM_exists_ok (xs := xs) fun y member => each y (List.mem_cons_of_mem x member)
    rw [List.flatMapM_cons]
    simp only [firstOk, restOk, bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl⟩

/-- Before Gloas, the voting source of a held block reads, at most the store's current epoch. -/
private theorem getVotingSource_le
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    (sound : Invariant anchorState) (slots : 0 < config.SLOT_DURATION_MS)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot) {epoch : Epoch}
    (epochOk : store.getCurrentStoreEpoch config = .ok epoch) {root : Root}
    {block : ForkedBeaconBlock preset} (found : store.blocks[root]? = some block) :
    ∃ source, store.getVotingSource config root = .ok source ∧ source.epoch ≤ epoch := by
  have reachable := forward.reachable
  have holds : store.StatesHold fork := (reachable.ordered sound).2
  have pulledLe : ∀ {r : Root} {state pulled : BeaconState preset fork},
      store.blockStates[r]? = some ⟨fork, state⟩ →
        processJustificationAndFinalization config state = .ok pulled →
      pulled.currentJustifiedCheckpoint.epoch ≤ epoch := fun stateFound pulledOk =>
    UInt64.le_trans (processJustificationAndFinalization_invariant (holds stateFound).ordered
      (holds stateFound).settled pulledOk).2.2.1
      (forward.blockState_epoch_le_current slots anchorSlot epochOk _ _ stateFound)
  have blockOk : store.block root = .ok block := Store.block_ok_iff.mpr found
  unfold Store.getVotingSource
  simp only [blockOk, epochOk, bind, Except.bind]
  split
  · have known : store.blocks.contains root := by
      rw [Std.TreeMap.contains_eq_isSome_getElem?, found]
      rfl
    obtain ⟨checkpoint, entry⟩ :=
      Option.isSome_iff_exists.mp (reachable.unrealizedJustification_isSome known)
    simp only [entry]
    refine ⟨checkpoint, rfl, ?_⟩
    rcases reachable.unrealizedJustification_origin entry with ⟨same, anchorHeld⟩ |
      ⟨state, pulled, stateFound, pulledOk, rfl⟩
    · rw [same]
      exact forward.blockState_epoch_le_current slots anchorSlot epochOk _ _ anchorHeld
    · exact pulledLe stateFound pulledOk
  · obtain ⟨_, atFork⟩ := reachable.block_of_fork found
    obtain ⟨state, stateFound, -⟩ := reachable.blockStatesFromParents (atFork ▸ found)
    simp only [Store.forkedBlockState_ok_iff.mpr stateFound, pure, Except.pure]
    refine ⟨_, rfl, ?_⟩
    exact UInt64.le_trans (UInt64.le_trans (holds stateFound).settled (getPreviousEpoch_le state))
      (forward.blockState_epoch_le_current slots anchorSlot epochOk _ _ stateFound)

/-- Before Gloas, the viability of a held leaf can be computed. -/
private theorem isViableLeaf_exists
    -- Premise of the proposal step.
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    (sound : Invariant anchorState)
    -- Premise of the proposal step.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- Premise of the proposal step.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot) {epoch : Epoch}
    -- Premise of the proposal step.
    (epochOk : store.getCurrentStoreEpoch config = .ok epoch)
    -- Premise of the proposal step.
    (room : epoch.toNat + 2 < 2 ^ 64) {node : ForkChoiceNode}
    -- Premise of the proposal step.
    {block : ForkedBeaconBlock preset} (found : store.blocks[node.root]? = some block)
    -- Premise of the proposal step.
    (finalOk : ∃ checkpoint,
      store.getCheckpointBlock fork node.root store.finalizedCheckpoint.epoch = .ok checkpoint) :
    -- Resulting proposal invariant.
    ∃ viable, store.isViableLeaf config fork node = .ok viable := by
  obtain ⟨source, sourceOk, sourceLe⟩ :=
    getVotingSource_le forward sound slots anchorSlot epochOk found
  obtain ⟨checkpoint, checkpointOk⟩ := finalOk
  have boundOk : addChecked source.epoch 2 = .ok (source.epoch + 2) := addChecked_of_lt (by
    have := UInt64.le_iff_toNat_le.mp sourceLe
    simp only [UInt64.reduceToNat]
    omega)
  unfold Store.isViableLeaf
  simp only [epochOk, sourceOk, checkpointOk, boundOk, bind, Except.bind, Except.mapError]
  split <;> exact ⟨_, rfl⟩

/-- The viable nodes of a forward-reachable store can be computed. -/
private theorem getFilteredNodeTree_exists
    -- Premise of the proposal step.
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    (sound : Invariant anchorState)
    -- Premise of the proposal step.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- Premise of the proposal step.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Premise of the proposal step.
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- Premise of the proposal step.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- Premise of the proposal step.
    (seeds : (2 ^ 64 - 1) / (config.SLOT_DURATION_MS.toNat * preset.SLOTS_PER_EPOCH.toNat) +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- Premise of the proposal step.
    (history : 2 ≤ preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Premise of the proposal step.
    (justifiedHeld : ∃ block, store.blocks[store.justifiedCheckpoint.root]? = some block) :
    -- Resulting proposal invariant.
    ∃ nodes, store.getFilteredNodeTree config fork = .ok nodes := by
  have reachable := forward.reachable
  have lower := reachable.parentsBelow anchorSlot unknown
  obtain ⟨current, currentOk, -, -⟩ := forward.slots_le_current slots anchorSlot
  have epochOk : store.getCurrentStoreEpoch config = .ok (computeEpochAtSlot preset current) := by
    simp [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
  have epochNat : (computeEpochAtSlot preset current).toNat =
      current.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    simp [computeEpochAtSlot, UInt64.toNat_div]
  have currentLe := computeSlotAtTimeMs_le (mapError_ok_iff.mp currentOk)
  have epochLe : (computeEpochAtSlot preset current).toNat ≤
      (2 ^ 64 - 1) / (config.SLOT_DURATION_MS.toNat * preset.SLOTS_PER_EPOCH.toNat) := by
    rw [epochNat, ← Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_right currentLe
  have room : (computeEpochAtSlot preset current).toNat + 2 < 2 ^ 64 := by
    have := seeds
    omega
  have finalLe : store.finalizedCheckpoint.epoch ≤ computeEpochAtSlot preset current :=
    UInt64.le_trans (reachable.finalized_le_justified sound)
      (forward.justified_epoch_le_current sound slots anchorSlot epochOk).1
  have anchorLe : getCurrentEpoch anchorState ≤ store.finalizedCheckpoint.epoch := by
    rcases UInt64.le_total store.finalizedCheckpoint.epoch (getCurrentEpoch anchorState) with
      le | le
    · exact UInt64.le_of_eq (reachable.finalized_eq_anchor_of_epoch_le le).1.symm
    · exact le
  obtain ⟨boundary, boundaryOk⟩ : ∃ boundary,
      computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok boundary := by
    have fits : store.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
      have le := UInt64.le_iff_toNat_le.mp finalLe
      have := Nat.div_mul_le_self current.toNat preset.SLOTS_PER_EPOCH.toNat
      have := current.toNat_lt
      calc _ ≤ (computeEpochAtSlot preset current).toNat * preset.SLOTS_PER_EPOCH.toNat :=
            Nat.mul_le_mul_right _ le
        _ < 2 ^ 64 := by rw [epochNat]; omega
    unfold computeStartSlotAtEpoch
    exact ⟨_, mulChecked_of_lt fits⟩
  have aboveAnchor : anchorBlock.slot ≤ boundary := by
    have floor := computeStartSlotAtEpoch_computeEpochAtSlot (preset := preset) anchorState.slot
    refine UInt64.le_trans (le_computeStartSlotAtEpoch_of_isStartSlotAtEpoch anchorBoundary
      anchorSlot floor) ?_
    rw [UInt64.le_iff_toNat_le, (computeStartSlotAtEpoch_ok_iff.mp floor).2,
      (computeStartSlotAtEpoch_ok_iff.mp boundaryOk).2]
    exact Nat.mul_le_mul_right _ (UInt64.le_iff_toNat_le.mp anchorLe)
  obtain ⟨anchorRoot, -, anchorFound⟩ := reachable.anchor_known
  have orphansLe : ∀ (root : Root) (orphan : ForkedBeaconBlock preset),
      store.blocks[root]? = some orphan → store.blocks[orphan.parentRoot]? = none →
      orphan.slot ≤ boundary := fun _ _ found orphan =>
    UInt64.le_trans (reachable.orphans_le anchorSlot found orphan anchorFound)
      aboveAnchor
  suffices held : ∀ (node : ForkChoiceNode) (block : ForkedBeaconBlock preset),
      store.blocks[node.root]? = some block →
      ∃ nodes, store.filterNodeTree config fork node = .ok nodes by
    obtain ⟨block, found⟩ := justifiedHeld
    exact held _ block found
  intro node
  induction hrank : store.nodeRank node using Nat.strong_induction_on generalizing node with
  | _ rank ih =>
  intro block found
  obtain ⟨children, childrenOk, heldChildren⟩ := Store.getNodeChildren_held lower found
  rw [Store.filterNodeTree, childrenOk]
  simp only [bind, Except.bind]
  split
  · obtain ⟨ancestor, walk⟩ := Store.getAncestor_ok_of_orphans_le (fork := fork) lower orphansLe
      (node := ⟨node.root, .pending⟩) found
    obtain ⟨viable, viableOk⟩ := isViableLeaf_exists forward sound slots
      anchorSlot epochOk room found ⟨ancestor.root, by
        simp [Store.getCheckpointBlock, boundaryOk, walk, Except.mapError, bind, Except.bind,
          pure, Except.pure]⟩
    simp only [viableOk]
    exact ⟨_, rfl⟩
  · -- Each child is held, above its parent, so it ranks lower and recurses.
    have each : ∀ child ∈ children, ∃ below,
        (if _lower : store.nodeRank child < store.nodeRank node then
          store.filterNodeTree config fork child
        else throw (.parentSlotNotLower child.root)) = .ok below := by
      intro child member
      obtain ⟨childBlock, childFound, lowerRank⟩ := heldChildren child member
      simp only [lowerRank, ↓reduceDIte]
      exact ih _ (hrank ▸ lowerRank) child rfl childBlock childFound
    obtain ⟨viable, viableOk⟩ := flatMapM_exists_ok each
    simp only [viableOk]
    exact ⟨_, rfl⟩

/-! ## The chain of a held state -/

/-- The chain of blocks from the anchor state to a held state. -/
private theorem chain_of_held {limits : BlockLimits}
    -- Premise of the proposal step.
    (reached : store.ForwardReachableWith config .bls anchorState anchorBlock)
    -- Premise of the proposal step.
    (slots : 0 < config.SLOT_DURATION_MS) (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Premise of the proposal step.
    (consensus : fork.consensus = fork) {current : Slot}
    -- Premise of the proposal step.
    (currentOk : store.getCurrentSlot config = .ok current)
    -- Premise of the proposal step.
    (early : ∀ next ∈ config.nextConsensusFork fork,
      current.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- Premise of the proposal step.
    (pq : current.toNat / preset.SLOTS_PER_EPOCH.toNat < config.PQ_FORK_EPOCH.toNat)
    -- Premise of the proposal step.
    (bounded : ∀ (root : Root) (block : BeaconBlock preset fork),
      store.blocks[root]? = some ⟨fork, block⟩ → block ≠ anchorBlock →
        BlockBounded limits block.body)
    -- Premise of the proposal step.
    (signers : ∀ (root : Root) (state : BeaconState preset fork),
      store.blockStates[root]? = some ⟨fork, state⟩ →
        SignersAtEnds config .bls ⟨fork, state⟩ (current.toNat - state.slot.toNat))
    {root : Root} {state : BeaconState preset fork}
    -- Premise of the proposal step.
    (held : store.blockStates[root]? = some ⟨fork, state⟩) :
    -- Resulting proposal invariant.
    ∃ count spent, ChainReaches config .bls limits ⟨fork, anchorState⟩ count spent
      ⟨fork, state⟩ := by
  obtain ⟨current', currentOk', -, statesLe⟩ :=
    reached.forwardReachable.slots_le_current slots anchorSlot
  obtain rfl : current = current' := Except.ok.inj (currentOk.symm.trans currentOk')
  refine reached.reachable.blockState_induction reached.blockStatesFromParents
    (fun _ state => ∃ count spent, ChainReaches config .bls limits ⟨fork, anchorState⟩ count
      spent ⟨fork, state⟩) (fun _ _ => ⟨0, 0, .start⟩) ?_ held
  intro root block parentState state checks engine signed found stateHeld other allowed message
    parentHeld transitioned ⟨count, spent, prior⟩
  subst allowed
  subst message
  obtain ⟨later, atSlot⟩ := stateTransition_slot transitioned
  have stateLe := UInt64.le_iff_toNat_le.mp (statesLe _ _ stateHeld)
  rw [atSlot] at stateLe
  have ahead := UInt64.lt_iff_toNat_lt.mp later
  refine ⟨_, _, .block (engine := engine) (validateResult := true) prior
    (bounded _ _ found other) ?_ (.of_lt_pq ?_) ?_⟩
  · intro steps below
    exact signers _ _ parentHeld steps (by dsimp only at below ⊢; omega)
  · dsimp only
    rw [Nat.add_sub_cancel' ahead.le]
    exact (Nat.div_le_div_right stateLe).trans_lt pq
  · rw [stateTransitionAcross_of_before consensus fun next scheduled =>
      stateLe.trans_lt (early next scheduled)]
    exact transitioned

/-- Empty slots before the next fork epoch keep the fork of the state. -/
private theorem fork_of_advanceSlotsAcross {checks : SignatureChecks} {state : BeaconState
    -- Premise of the proposal step.
    preset fork}
    -- Premise of the proposal step.
    {last : Slot} (early : ∀ next ∈ config.nextConsensusFork fork,
      last.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- Premise of the proposal step.
    {steps : Nat} (le : state.slot.toNat + steps ≤ last.toNat)
    {reached : ForkedBeaconState preset}
    -- Premise of the proposal step.
    (computed : advanceSlotsAcross config checks steps ⟨fork, state⟩ = .ok reached) :
    -- Resulting proposal invariant.
    reached.fork = fork := by
  rcases Nat.eq_zero_or_pos steps with rfl | positive
  · cases computed
    rfl
  have room : last.toNat < 2 ^ 64 := last.toNat_lt
  have slotNat : (UInt64.ofNat (state.slot.toNat + steps)).toNat = state.slot.toNat + steps :=
    UInt64.toNat_ofNat_of_lt' (show _ < 2 ^ 64 by omega)
  have across : processSlotsAcross config checks ⟨fork, state⟩
      (UInt64.ofNat (state.slot.toNat + steps)) = .ok reached :=
    processSlotsAcross_ok_iff.mpr ⟨UInt64.lt_iff_toNat_lt.mpr (by dsimp only; omega), by
      dsimp only
      rw [slotNat, Nat.add_sub_cancel_left]
      exact computed⟩
  rw [processSlotsAcross_of_before fun next scheduled => by
    have := early next scheduled
    omega] at across
  cases slotsOk : processSlots config checks state
      (UInt64.ofNat (state.slot.toNat + steps)) with
  | error fault => rw [slotsOk] at across; cases across
  | ok value => rw [slotsOk] at across; cases across; rfl

/-- A state that keeps the facts of a chain has its effective balances within the budget. -/
private theorem budgeted {start : RunStart} {step : BlockStep}
    {budget epochs lastEpoch startEpoch blocks : Nat} {state : BeaconState preset fork}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (holds : ChainHolds config start step budget startEpoch blocks state)
    (within : state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs) :
    effectiveBalanceSum state ≤ budget := by
  rw [← getCurrentEpoch_toNat] at within
  exact holds.bounded.effective_le (holds.run conditions within) (by omega)

/-- The one consensus fork before Altair is Phase 0. -/
private theorem phase0_of_lt_altair : ∀ fork : Fork, fork.consensus = fork → fork < .altair →
    fork = .phase0 := by
  intro fork
  cases fork <;> decide

/-! ## The answer on mainnet -/

variable {fork : Fork} {anchorState : BeaconState Preset.mainnet fork}
  {anchorBlock : BeaconBlock Preset.mainnet fork} {store : Store Preset.mainnet}

/-- Each held state goes through the empty slots, and the store has a head. -/
private theorem slots_and_head
    -- The fork is a consensus fork before Gloas.
    (before : fork < .glamsterdam) (consensus : fork.consensus = fork)
    -- The handlers build the store from the anchor with real signature checks.
    (reached : store.ForwardReachableWith Config.mainnet .bls anchorState anchorBlock)
    -- The anchor block starts an epoch, is not after its state, and its parent is not held.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Premise of the proposal step.
    (boundary : isStartSlotAtEpoch Preset.mainnet anchorBlock.slot = .ok true)
    -- Premise of the proposal step.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- The anchor state keeps the facts of a chain, with the mainnet start, step and budget.
    {startEpoch blocks : Nat} (started : startEpoch ≤ 2 ^ 40)
    (holds : ChainHolds Config.mainnet (RunStart.mainnet startEpoch) BlockStep.mainnet (2 ^ 57)
      startEpoch blocks anchorState)
    -- The current slot is before the next fork, and within 6500 epochs of the first epoch.
    {current : Slot} (currentOk : store.getCurrentSlot Config.mainnet = .ok current)
    -- Premise of the proposal step.
    (early : ∀ next ∈ Config.mainnet.nextConsensusFork fork,
      current.toNat < next.2.toNat * Preset.mainnet.SLOTS_PER_EPOCH.toNat)
    -- Premise of the proposal step.
    (within : current.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + 6500)
    -- Each held block after the anchor is within the mainnet limits.
    (bounded : ∀ (root : Root) (block : BeaconBlock Preset.mainnet fork),
      store.blocks[root]? = some ⟨fork, block⟩ → block ≠ anchorBlock →
        BlockBounded BlockLimits.mainnet block.body)
    -- The blocks of the chain to a held state spend at most the mainnet allowance.
    (allowance : ∀ (root : Root) (state : BeaconState Preset.mainnet fork),
      store.blockStates[root]? = some ⟨fork, state⟩ → ∀ count spent,
        ChainReaches Config.mainnet .bls BlockLimits.mainnet ⟨fork, anchorState⟩ count spent
          ⟨fork, state⟩ → spent ≤ BlockStep.mainnet.allowance)
    -- On the empty slots after a held state, the signers hold at most the active balance.
    (signers : ∀ (root : Root) (state : BeaconState Preset.mainnet fork),
      store.blockStates[root]? = some ⟨fork, state⟩ →
        SignersAtEnds Config.mainnet .bls ⟨fork, state⟩ (current.toNat - state.slot.toNat))
    -- On the same slots, the random draws of the epoch transitions end.
    (draws : ∀ (root : Root) (state : BeaconState Preset.mainnet fork),
      store.blockStates[root]? = some ⟨fork, state⟩ →
        DrawsEnd Config.mainnet .bls ⟨fork, state⟩ (current.toNat - state.slot.toNat))
    -- The store holds the state of its justified checkpoint.
    {justified : BeaconState Preset.mainnet fork}
    -- Premise of the proposal step.
    (justifiedHeld :
      store.checkpointState store.justifiedCheckpoint = .ok ⟨fork, justified⟩) :
    -- Each held state goes through the empty slots to each later slot up to the current one.
    (∀ (root : Root) (state : BeaconState Preset.mainnet fork) (slot : Slot),
      store.blockStates[root]? = some ⟨fork, state⟩ → state.slot < slot → slot ≤ current →
        ∃ after, processSlots Config.mainnet .bls state slot = .ok after) ∧
      -- Each held state ends a chain of blocks within the allowance.
      (∀ (root : Root) (state : BeaconState Preset.mainnet fork),
        store.blockStates[root]? = some ⟨fork, state⟩ → ∃ count spent,
          ChainReaches Config.mainnet .bls BlockLimits.mainnet ⟨fork, anchorState⟩ count spent
            ⟨fork, state⟩) ∧
      -- The store has a head.
      ∃ head, store.getHead Config.mainnet fork = .ok head := by
  have forward := reached.forwardReachable
  have slots : 0 < Config.mainnet.SLOT_DURATION_MS := by decide
  have far : Config.mainnet.PQ_FORK_EPOCH.toNat = 2 ^ 64 - 1 := by decide
  -- Each held state ends a chain of blocks from the anchor state.
  have chains : ∀ (root : Root) (state : BeaconState Preset.mainnet fork),
      store.blockStates[root]? = some ⟨fork, state⟩ → ∃ count spent,
        ChainReaches Config.mainnet .bls BlockLimits.mainnet ⟨fork, anchorState⟩ count spent
          ⟨fork, state⟩ ∧ spent ≤ BlockStep.mainnet.allowance := by
    intro root state held
    obtain ⟨count, spent, chain⟩ := chain_of_held reached slots anchorSlot consensus currentOk
      early (by have := current.toNat_lt; omega) bounded signers held
    exact ⟨count, spent, chain, allowance _ _ held _ _ chain⟩
  -- So each slot advance from it succeeds, and keeps the effective balances within the budget.
  have advance : ∀ (root : Root) (state : BeaconState Preset.mainnet fork) (slot : Slot),
      store.blockStates[root]? = some ⟨fork, state⟩ → state.slot < slot → slot ≤ current →
        ∃ after, processSlots Config.mainnet .bls state slot = .ok after ∧
          effectiveBalanceSum after ≤ 2 ^ 57 := by
    intro root state slot held later le
    have leNat := UInt64.le_iff_toNat_le.mp le
    have ahead := UInt64.lt_iff_toNat_lt.mp later
    obtain ⟨count, spent, chain, spentLe⟩ := chains root state held
    have notDue : ∀ next ∈ Config.mainnet.nextConsensusFork fork,
        slot.toNat < next.2.toNat * Preset.mainnet.SLOTS_PER_EPOCH.toNat :=
      fun next scheduled => leNat.trans_lt (early next scheduled)
    have slotWithin := (Nat.div_le_div_right (c := Preset.mainnet.SLOTS_PER_EPOCH.toNat)
      leNat).trans within
    obtain ⟨after, computed, kept⟩ := processSlotsAcross_exists_ok_of_chain_mainnet started holds
      chain spentLe later slotWithin
      (fun steps below => signers _ _ held steps (by dsimp only at below ⊢; omega))
      (fun steps below => draws _ _ held steps (by dsimp only at below ⊢; omega))
      (fun steps below next nextOk gloas => absurd gloas (by
        -- The states on the way stay at the fork, which is before Gloas.
        rw [fork_of_advanceSlotsAcross notDue (by dsimp only at below; omega) nextOk]
        exact Nat.not_le_of_lt before))
      (fun altair => by
        -- The first fork ends long before the limit on its epochs.
        have limit := Preset.epochLimitBeforeAltair_mainnet
        obtain rfl := phase0_of_lt_altair fork consensus altair
        have due := notDue _ rfl
        have epoch : Config.mainnet.ALTAIR_FORK_EPOCH.toNat = 74240 := by decide
        have length : Preset.mainnet.SLOTS_PER_EPOCH.toNat = 32 := by decide
        dsimp only at due ⊢
        rw [epoch, length] at due
        rw [length]
        omega)
    rw [processSlotsAcross_of_before notDue] at computed
    cases slotsOk : processSlots Config.mainnet .bls state slot with
    | error fault => rw [slotsOk] at computed; cases computed
    | ok value =>
      rw [slotsOk] at computed
      cases computed
      refine ⟨value, rfl, budgeted ((chainConditions_mainnet started).spend spentLe) kept ?_⟩
      rw [(processSlots_slot slotsOk).2]
      exact slotWithin
  obtain ⟨current', currentOk', -, statesLe⟩ := forward.slots_le_current slots anchorSlot
  obtain rfl : current = current' := Except.ok.inj (currentOk.symm.trans currentOk')
  have epochOk : store.getCurrentStoreEpoch Config.mainnet =
      .ok (computeEpochAtSlot Preset.mainnet current) := by
    simp [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
  -- The justified state is a held state, or such a state after empty slots.
  obtain ⟨base, start, baseHeld, startOk, fromBase⟩ :=
    reached.checkpointStatesFromBlocks (Store.checkpointState_ok_iff.mp justifiedHeld)
  have light : effectiveBalanceSum justified ≤ 2 ^ 57 := by
    rcases fromBase with ⟨-, rfl⟩ | ⟨later, _, rfl, slotsOk⟩
    · obtain ⟨count, spent, chain, spentLe⟩ := chains _ _ baseHeld
      have baseWithin := (Nat.div_le_div_right (c := Preset.mainnet.SLOTS_PER_EPOCH.toNat)
        (UInt64.le_iff_toNat_le.mp (statesLe _ _ baseHeld))).trans within
      exact budgeted ((chainConditions_mainnet started).spend spentLe)
        (ChainHolds.of_chainReaches (chainConditions_mainnet started) (Nat.le_refl _)
          (blockStep_covers_mainnet startEpoch) (by decide) (by decide) (by decide) holds chain
          spentLe baseWithin) baseWithin
    · have startLe : start ≤ current := by
        have epochLe := UInt64.le_iff_toNat_le.mp
          (forward.justified_epoch_le_current holds.invariant slots anchorSlot epochOk).1
        rw [UInt64.le_iff_toNat_le, (computeStartSlotAtEpoch_ok_iff.mp startOk).2]
        refine (Nat.mul_le_mul_right _ epochLe).trans ?_
        simp only [computeEpochAtSlot, UInt64.toNat_div]
        exact Nat.div_mul_le_self _ _
      obtain ⟨after, computed, small⟩ := advance _ _ _ baseHeld later startLe
      rw [slotsOk] at computed
      cases computed
      exact small
  -- The viable nodes are computed and the justified stake is small, so the head exists.
  obtain ⟨nodes, tree⟩ := getFilteredNodeTree_exists forward holds.invariant slots anchorSlot
    boundary unknown (by decide) (by decide) (forward.reachable.known_of_blockState baseHeld)
  obtain ⟨head, found⟩ := Store.getHead_exists before forward anchorSlot unknown (by decide)
    Config.proposerScoreFits_mainnet tree justifiedHeld
    ((Store.headWeightAtMost_of_effectiveBalanceSum_le store light _
      fun _ member => .inl member).trans (by decide))
  refine ⟨fun root state slot held later le => ?_, fun root state held =>
    (chains root state held).imp fun _ h => h.imp fun _ both => both.1, head, found⟩
  obtain ⟨after, computed, -⟩ := advance root state slot held later le
  exact ⟨after, computed⟩

end Store

section Halves

open EthLib EthLib.Consensus Base Uint64 Serialization.Ssz

variable {fork : Fork} {store : Store Preset.mainnet}
  {anchorState : BeaconState Preset.mainnet fork} {anchorBlock : BeaconBlock Preset.mainnet fork}

/-- On a mainnet store, the handler finishes each new block whose checks pass. -/
private theorem finishes
    -- Premise of the proposal step.
    (electra : .pectra ≤ fork) (before : fork < .glamsterdam) (consensus : fork.consensus = fork)
    (reached : store.ForwardReachableWith Config.mainnet .bls anchorState anchorBlock)
    -- Premise of the proposal step.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Premise of the proposal step.
    (boundary : isStartSlotAtEpoch Preset.mainnet anchorBlock.slot = .ok true)
    -- Premise of the proposal step.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- Premise of the proposal step.
    {startEpoch blocks : Nat} (started : startEpoch ≤ 2 ^ 40)
    (holds : ChainHolds Config.mainnet (RunStart.mainnet startEpoch) BlockStep.mainnet (2 ^ 57)
      startEpoch blocks anchorState)
    (flags : TargetFlagsVoted Set.univ anchorState)
    -- Premise of the proposal step.
    {current : Slot} (currentOk : store.getCurrentSlot Config.mainnet = .ok current)
    -- Premise of the proposal step.
    (atFork : Config.mainnet.consensusForkAtEpoch (computeEpochAtSlot Preset.mainnet current) =
      fork)
    -- Premise of the proposal step.
    (early : ∀ next ∈ Config.mainnet.nextConsensusFork fork,
      current.toNat < next.2.toNat * Preset.mainnet.SLOTS_PER_EPOCH.toNat)
    -- Premise of the proposal step.
    (within : current.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + 6500)
    -- Premise of the proposal step.
    {dependent : Slot} (dependentOk : computeShufflingDependentSlot Preset.mainnet
      (computeEpochAtSlot Preset.mainnet current) = .ok dependent)
    -- Premise of the proposal step.
    (anchorLe : anchorBlock.slot ≤ dependent)
    -- Premise of the proposal step.
    (bounded : ∀ (root : Root) (block : BeaconBlock Preset.mainnet fork),
      store.blocks[root]? = some ⟨fork, block⟩ → block ≠ anchorBlock →
        BlockBounded BlockLimits.mainnet block.body)
    -- Premise of the proposal step.
    (allowance : ∀ (root : Root) (state : BeaconState Preset.mainnet fork),
      store.blockStates[root]? = some ⟨fork, state⟩ → ∀ count spent,
        ChainReaches Config.mainnet .bls BlockLimits.mainnet ⟨fork, anchorState⟩ count spent
          ⟨fork, state⟩ → spent ≤ BlockStep.mainnet.allowance)
    -- Premise of the proposal step.
    (signers : ∀ (root : Root) (state : BeaconState Preset.mainnet fork),
      store.blockStates[root]? = some ⟨fork, state⟩ →
        SignersAtEnds Config.mainnet .bls ⟨fork, state⟩ (current.toNat - state.slot.toNat))
    -- Premise of the proposal step.
    (draws : ∀ (root : Root) (state : BeaconState Preset.mainnet fork),
      store.blockStates[root]? = some ⟨fork, state⟩ →
        DrawsEnd Config.mainnet .bls ⟨fork, state⟩ (current.toNat - state.slot.toNat))
    {justified : BeaconState Preset.mainnet fork}
    -- Premise of the proposal step.
    (justifiedHeld :
      store.checkpointState store.justifiedCheckpoint = .ok ⟨fork, justified⟩)
    {sources : BlockSources Preset.mainnet fork}
    {signed : SignedBeaconBlock Preset.mainnet fork} {root : Root}
    -- Premise of the proposal step.
    (hash : SszType.hashTreeRoot signed.message = .ok root)
    {state : BeaconState Preset.mainnet fork}
    -- Premise of the proposal step.
    (valid : store.validateOnBlock Config.mainnet .bls sources signed root = .ok state)
    (small : BlockBounded BlockLimits.mainnet signed.message.body)
    -- Premise of the proposal step.
    (free : ∀ spent : ChainSpend, spent + blockSpend signed.message.body = spent)
    -- Premise of the proposal step.
    (large : ∀ total, getTotalActiveBalance state = .ok total →
      3 * Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 * total.toNat) :
    -- Resulting proposal invariant.
    ∃ after, store.onBlock Config.mainnet .bls sources signed = .ok after := by
  have forward := reached.forwardReachable
  have reachable := reached.reachable
  have slots : 0 < Config.mainnet.SLOT_DURATION_MS := by decide
  simp only [Store.onBlock, hash, bind, Except.bind, Except.mapError]
  by_cases held : store.blocks.contains root = true
  · exact ⟨store, by rw [ite_eq_left held]; rfl⟩
  rw [ite_eq_right held]
  have fresh : store.blocks[root]? = none := by
    cases found : store.blocks[root]? with
    | none => rfl
    | some block =>
      refine absurd ?_ held
      rw [Std.TreeMap.contains_iff_mem, Std.TreeMap.mem_iff_isSome_getElem?, found]
      rfl
  obtain ⟨-, chains, head, headOk⟩ := slots_and_head before consensus reached anchorSlot
    boundary unknown started holds currentOk early within bounded allowance signers draws
    justifiedHeld
  -- The state of the parent is held at this fork, and the block is not from the future.
  obtain ⟨⟨preFork, pre⟩, preFound, -, -, across⟩ := Store.validateOnBlock_ok valid
  obtain rfl : preFork = fork := reachable.fork_of_blockState preFound
  have notFuture : signed.message.slot ≤ current := by
    obtain ⟨⟨now, nowOk, le⟩, -, -⟩ := Store.validateOnBlock_checks valid
    rw [currentOk, Except.ok.injEq] at nowOk
    exact nowOk ▸ le
  have slotLe := UInt64.le_iff_toNat_le.mp notFuture
  have transitioned : stateTransition Config.mainnet .bls sources.engine pre signed true =
      .ok state := by
    rwa [stateTransitionAcross_of_before consensus fun next scheduled =>
      slotLe.trans_lt (early next scheduled)] at across
  obtain ⟨later, atSlot⟩ := stateTransition_slot transitioned
  have ahead := UInt64.lt_iff_toNat_lt.mp later
  -- The new state extends the chain of its parent, so it keeps the facts of the chain.
  obtain ⟨count, spent, prior⟩ := chains _ _ preFound
  have far : Config.mainnet.PQ_FORK_EPOCH.toNat = 2 ^ 64 - 1 := by decide
  have reaches : ChainReaches Config.mainnet .bls BlockLimits.mainnet ⟨preFork, anchorState⟩
      (count + 1) (spent + blockSpend signed.message.body) ⟨preFork, state⟩ := by
    refine .block (engine := sources.engine) (validateResult := true) prior small ?_
      (.of_lt_pq ?_) across
    · intro steps below
      exact signers _ _ preFound steps (by dsimp only at below ⊢; omega)
    · dsimp only
      rw [Nat.add_sub_cancel' ahead.le, far]
      have down := (Nat.div_le_div_right (c := Preset.mainnet.SLOTS_PER_EPOCH.toNat)
        slotLe).trans within
      omega
  have spentLe : spent + blockSpend signed.message.body ≤ BlockStep.mainnet.allowance := by
    rw [free]
    exact allowance _ _ preFound _ _ prior
  have stateWithin : state.slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤
      startEpoch + 6500 := by
    rw [atSlot]
    exact (Nat.div_le_div_right slotLe).trans within
  have kept := ChainHolds.of_chainReaches (chainConditions_mainnet started) (Nat.le_refl _)
    (blockStep_covers_mainnet startEpoch) (by decide) (by decide) (by decide) holds reaches
    spentLe stateWithin
  have light : effectiveBalanceSum state ≤ 2 ^ 57 :=
    budgeted ((chainConditions_mainnet started).spend spentLe) kept stateWithin
  have length : Preset.mainnet.SLOTS_PER_EPOCH.toNat = 32 := by decide
  have ring : Preset.mainnet.SLOTS_PER_HISTORICAL_ROOT.toNat = 8192 := by decide
  -- Each target flag of the new state comes from a vote, for a root that the state reads.
  have voted : TargetFlagsVoted Set.univ state := by
    obtain ⟨parentFlags, parentPending, parentEarly⟩ := reached.held_participation
      (votes := Set.univ) anchorSlot (by decide) (by decide) (by decide) flags holds.voted
      holds.early preFound
    obtain ⟨run, rfl⟩ := stateTransition_steps transitioned
    obtain ⟨slotFlags, slotPending, -⟩ := votedParticipation_processSlots (votes := Set.univ)
      (by decide) (by decide) (by decide) (parentFlags.mono (Set.subset_univ _))
      (parentPending.mono (Set.subset_univ _)) parentEarly run.advancedOk
    exact (votedParticipation_processBlock (by decide) slotFlags slotPending
      (Set.subset_univ _) run.block.processedOk).1
  obtain ⟨pulled, pulledOk⟩ := pulled_exists_ok (config := Config.mainnet)
    (Nat.le_trans (by decide) electra) (by decide) (by decide)
    (by
      rw [atSlot, ring]
      rw [length] at within
      omega)
    (BeaconState.registryWithinLimit_of_lt before state) kept.invariant.ordered
    kept.invariant.settled
    (by
      have increment : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat = 10 ^ 9 := by decide
      rw [increment]
      omega)
    kept.shaped.participationMatches voted large
  -- Each walk to the dependent slot ends in the store, and the new block keeps it.
  obtain ⟨anchorRoot, -, anchorFound⟩ := reachable.anchor_known
  have walksOld : ∀ (r : Root) b, store.blocks[r]? = some b →
      ∃ a, store.getAncestor preFork ⟨r, .pending⟩ dependent = .ok a := fun r b found =>
    Store.getAncestor_ok_of_orphans_le (reachable.parentsBelow anchorSlot unknown)
      (fun _ _ found orphan => UInt64.le_trans
        (reachable.orphans_le anchorSlot found orphan anchorFound) anchorLe) found
  have walks : ∀ s : Store Preset.mainnet,
      s.blocks = store.blocks.insert root ⟨preFork, signed.message⟩ →
      ∀ (r : Root) b, s.blocks[r]? = some b →
        ∃ a, s.getAncestor preFork ⟨r, .pending⟩ dependent = .ok a := by
    intro s blocks r b found
    have keeps : ∀ {c : Root} {x : ForkedBeaconBlock Preset.mainnet},
        store.blocks[c]? = some x → s.blocks[c]? = some x := by
      intro c x old
      rw [blocks, getElem?_insert_root]
      split
      · rename_i eq
        rw [← eq, fresh] at old
        cases old
      · exact old
    by_cases own : root = r
    · subst own
      have self : s.blocks[root]? = some ⟨preFork, signed.message⟩ := by
        rw [blocks]
        simp
      by_cases le : signed.message.slot ≤ dependent
      · exact ⟨_, Store.getAncestor_of_le self le⟩
      · obtain ⟨parent, parentFound⟩ := reachable.known_of_blockState preFound
        obtain ⟨a, walk⟩ := walksOld _ _ parentFound
        have lower : parent.slot < signed.message.slot :=
          UInt64.lt_of_le_of_lt
            (reachable.slot_le_of_blockState anchorSlot parentFound preFound) later
        refine ⟨a, (Store.getAncestor_step (node := ⟨root, .pending⟩) self le
          (keeps parentFound) lower).trans ?_⟩
        rw [Store.parentPayloadStatus_of_lt before]
        exact Store.getAncestor_of_blocks keeps walk
    · rw [blocks, getElem?_insert_root, ite_eq_right own] at found
      obtain ⟨a, walk⟩ := walksOld _ _ found
      exact ⟨a, Store.getAncestor_of_blocks keeps walk⟩
  have dueOk : ∃ due, getAttestationDueMs Config.mainnet preFork = .ok due := by
    have late : ¬ .glamsterdam ≤ preFork := Nat.not_le_of_lt before
    unfold getAttestationDueMs
    simp only [late, ↓reduceIte]
    exact ⟨_, rfl⟩
  obtain ⟨due, dueOk⟩ := dueOk
  obtain ⟨start, startOk⟩ := slotStart_exists (show computeSlotAtTimeMs Config.mainnet
    store.genesisTimeMs store.timeMs = .ok current by
      unfold Store.getCurrentSlot at currentOk
      exact mapError_ok_iff.mp currentOk)
  exact addBlock_of_head before valid currentOk startOk dueOk (by rw [atFork]; exact headOk)
    dependentOk walks pulledOk

end Halves

end NodeKeepsBlock

end NodeCatchesUp

section

open EthLib EthLib.Consensus Base Cryptography.Bls Serialization.Ssz Serialization.Ssz.SszType

section Steps

variable {preset : Preset} {fork : Fork} {config : Config}

/-- The header of a block passes, when it is at the slot and names the proposer and the parent. -/
private theorem processBlockHeader_honest
    -- The encoding of a block body is lawful.
    [LawfulSszType (BeaconBlockBody preset fork)]
    {state : BeaconState preset fork} {block : BeaconBlock preset fork}
    -- The block is at the slot of the state.
    (slot : block.slot = state.slot)
    -- The block names the proposer of the state.
    (proposer : getBeaconProposerIndex state = .ok block.proposerIndex)
    -- The block names the root of the latest block header as its parent.
    (parent : hashTreeRoot state.latestBlockHeader = .ok block.parentRoot)
    -- The proposer is the validator `validator` of the registry.
    {validator : Validator} (found : getValidator state block.proposerIndex = .ok validator)
    -- The proposer is not slashed.
    (notSlashed : validator.slashed = false)
    -- The state holds no block at its slot yet.
    (fresh : state.latestBlockHeader.slot < state.slot)
    -- The body is sized.
    (sized : SszType.Sized block.body) :
    -- The header passes.
    ∃ headed, processBlockHeader state block = .ok headed := by
  obtain ⟨bodyRoot, rooted⟩ := hashTreeRoot_total sized
  simp only [processBlockHeader, ensure, slot, fresh, proposer, parent,
    rooted, found, notSlashed, liftAccessor, liftSsz, Except.mapError, bind, Except.bind, pure,
    Except.pure, ↓reduceIte]
  exact ⟨_, rfl⟩

/-- The vote on the deposit contract passes when the votes leave room for one more. -/
private theorem processEth1Data_room (before : fork < .hegota) {state : BeaconState preset fork}
    {body : BeaconBlockBody preset fork}
    (room : (state.eth1DataVotes before).data.size <
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat)
    (fits : preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64) :
    ∃ after, processEth1Data before state body = .ok after := by
  -- The length of the period is a product that does not overflow.
  have product : Uint64.mulChecked preset.EPOCHS_PER_ETH1_VOTING_PERIOD preset.SLOTS_PER_EPOCH =
      .ok (preset.EPOCHS_PER_ETH1_VOTING_PERIOD * preset.SLOTS_PER_EPOCH) :=
    Uint64.mulChecked_ok_iff.mpr ⟨fits, by rw [UInt64.toNat_mul]; omega⟩
  have bound : ((state.eth1DataVotes before).data.push (body.eth1Data before)).size ≤
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat := by
    rw [Array.size_push]
    omega
  unfold processEth1Data
  simp only [bound, ↓reduceDIte, liftAccessor, liftArith, product, Except.mapError, bind,
    Except.bind, pure, Except.pure]
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- With no bit set, the sync aggregate checks the empty list of keys.

The committee must not be empty, or no bit set would mean that every member signed. -/
private theorem syncParticipantPubkeys_none [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
    (committee : SyncCommittee preset)
    {bits : Serialization.Ssz.Bitvector preset.SYNC_COMMITTEE_SIZE.toNat}
    (none : ∀ bit ∈ bits.bits.toList, bit = false) :
    syncParticipantPubkeys committee bits = .ok #[] := by
  have counted : bits.bits.toArray.countP id = 0 :=
    Array.countP_eq_zero.mpr fun bit member => by
      simp [none bit (by simpa using member)]
  have size := NeZero.ne preset.SYNC_COMMITTEE_SIZE.toNat
  unfold syncParticipantPubkeys
  -- No pair of a key and a bit has its bit set, so the list of signing keys is empty.
  have empty : (committee.pubkeys.toArray.zip bits.bits.toArray).filter (·.2) = #[] := by
    refine Array.filter_eq_empty_iff.mpr fun pair member => ?_
    have := none pair.2 (by simpa using (Array.of_mem_zip member).2)
    simp [this]
  simp only [counted, SyncCommittee.participantKeys, empty, Ne.symm size, Nat.not_lt_zero,
    ↓reduceIte, Array.map_empty]
  rfl

/-- Each member that did not sign loses the participant reward.

That passes for members of the registry. -/
private theorem foldlM_applySyncReward_unsigned {reward proposerReward : Gwei}
    {proposer : Except AccessorError ValidatorIndex} :
    ∀ (members : List (ValidatorIndex × Bool)) (state : BeaconState preset fork),
      (∀ member ∈ members, member.2 = false ∧ member.1.toNat < state.balances.data.size) →
      ∃ after, members.foldlM (applySyncReward reward proposerReward proposer) state = .ok after
  | [], state, _ => ⟨state, rfl⟩
  | member :: members, state, unsigned => by
    obtain ⟨absent, inside⟩ := unsigned member List.mem_cons_self
    have paid : applySyncReward reward proposerReward proposer state member =
        .ok (state.putBalance member.1.toNat inside
          (Uint64.saturatingSub state.balances.data[member.1.toNat] reward)) :=
      (applySyncReward_ok_iff_of_unsigned absent).mpr (decreaseBalance_eq_ok_iff.mpr ⟨inside, rfl⟩)
    rw [List.foldlM_cons, paid]
    exact foldlM_applySyncReward_unsigned members _ fun other later =>
      ⟨(unsigned other (.tail _ later)).1, by
        simpa [BeaconState.putBalance] using (unsigned other (.tail _ later)).2⟩

/-- A key that a validator of the registry holds names an index of the registry. -/
private theorem validatorIndexOfPubkey_exists {state : BeaconState preset fork}
    {pubkey : BLSPubkey} (within : state.RegistryWithinLimit)
    (held : ∃ validator ∈ state.validators.data.toList, validator.pubkey = pubkey) :
    ∃ index, validatorIndexOfPubkey state pubkey = .ok index ∧
      index.toNat < state.validators.data.size := by
  unfold validatorIndexOfPubkey
  cases located : state.validators.data.findIdx? (·.pubkey == pubkey) with
  | some position =>
    have there := (Array.findIdx?_eq_some_iff_getElem.mp located).1
    have limit := preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt
    unfold BeaconState.RegistryWithinLimit at within
    obtain ⟨index, named⟩ := Uint64.exists_toNat_eq (n := position) (by omega)
    refine ⟨index, ?_, by omega⟩
    simp only [liftAccessor_ok, liftArith, mapError_ok_iff]
    exact Uint64.ofNatChecked_ok_iff.mpr ⟨by omega, named⟩
  | none =>
    obtain ⟨validator, member, keyed⟩ := held
    have := Array.findIdx?_eq_none_iff.mp located validator (by simpa using member)
    simp [keyed] at this

/-- From Altair, an empty sync aggregate with the signature of the point at infinity passes. -/
private theorem processSyncAggregate_none [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
    -- The configuration `config` and state `state`, and the fork is Altair or later.
    {config : Config} {checks : SignatureChecks} {state : BeaconState preset fork}
    -- Premise of the proposal step.
    (altair : .altair ≤ fork ∧ fork < .pq)
    -- The sync aggregate `aggregate`.
    {aggregate : SyncAggregate preset}
    -- The aggregate sets no bit.
    (none : ∀ bit ∈ aggregate.syncCommitteeBits.bits.toList, bit = false)
    -- Its signature is the point at infinity.
    (infinity : aggregate.syncCommitteeSignature = Signatures.G2_POINT_AT_INFINITY)
    -- The state holds the root of the slot before its own.
    (rooted : ∃ root, getBlockRootAtSlot state (Uint64.saturatingSub state.slot 1) = .ok root)
    -- The reward of a member of the sync committee has a value.
    (rewarded : ∃ reward, syncParticipantReward state = .ok reward)
    -- Each key of the current sync committee is the key of a validator of the registry.
    (keys : ∀ pubkey ∈ (state.currentSyncCommittee altair).value.pubkeys.toList,
      ∃ validator ∈ state.validators.data.toList, validator.pubkey = pubkey)
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- The state has one balance for each validator.
    (matched : BalancesMatch state) :
    -- The sync aggregate step with the BLS checks passes.
    ∃ after, processSyncAggregate config checks state altair aggregate = .ok after := by
  obtain ⟨root, rootOk⟩ := rooted
  obtain ⟨reward, rewardOk⟩ := rewarded
  obtain ⟨share, shareOk, -⟩ :=
    BlockLedger.syncProposerReward_of_participant rewardOk
  obtain ⟨domain, domained⟩ := getDomain_total config state DOMAIN_SYNC_COMMITTEE
    (some (computeEpochAtSlot preset (Uint64.saturatingSub state.slot 1)))
  obtain ⟨signingRoot, signed⟩ := computeSigningRoot_total root (AlwaysSized.sized _) domain
  -- Each key of the committee names a validator of the registry.
  obtain ⟨members, membersOk, inside⟩ := mapM_exists_ok_forall
    (f := validatorIndexOfPubkey state)
    (holds := fun index : ValidatorIndex => index.toNat < state.validators.data.size)
    (state.currentSyncCommittee altair).value.pubkeys.toList
    fun pubkey member => validatorIndexOfPubkey_exists within (keys pubkey member)
  -- No member signed, so each pays its reward.
  obtain ⟨after, folded⟩ := foldlM_applySyncReward_unsigned (reward := reward)
    (proposerReward := share) (proposer := getBeaconProposerIndex state)
    (members.toArray.zip aggregate.syncCommitteeBits.bits.toArray).toList state
    fun ⟨index, bit⟩ listed => by
      have pair := List.of_mem_zip (by simpa using listed)
      unfold BalancesMatch at matched
      exact ⟨none bit (by simpa using pair.2), by rw [matched]; exact inside index pair.1⟩
  have arrayMembers : (state.currentSyncCommittee altair).value.pubkeys.toArray.mapM
      (validatorIndexOfPubkey state) = .ok members.toArray := by
    rw [Array.mapM_eq_mapM_toList]
    exact congrArg (List.toArray <$> ·) membersOk
  -- With no key, the signature of the point at infinity passes, whatever the checks.
  have verified : ∀ message, syncAggregateVerify checks #[] message
      aggregate.syncCommitteeSignature = true := fun message => by
    simp [syncAggregateVerify, infinity]
  -- The steps above are the values of a run, so the step succeeds with the state after the fold.
  refine ⟨after, processSyncAggregate_eq_result
    { pubkeys := #[], domain, root, signingRoot, reward, proposerReward := share,
      members := members.toArray, next := after,
      pubkeysOk := syncParticipantPubkeys_none _ none, domainOk := domained, rootOk,
      signingRootOk := signed, verified := verified _, rewardOk, proposerRewardOk := shareOk,
      membersOk := arrayMembers, nextOk := ?_ }⟩
  rw [← Array.foldlM_toList]
  exact folded

/-- What the header, the execution part and the vote keep for the later steps. -/
private def keptOf (state : BeaconState preset fork) :=
  (state.slot, state.validators, state.blockRoots, state.currentSyncCommittee, state.randaoMixes,
    state.proposerLookahead, state.eth1DataVotes)

/-- The execution part of a block keeps those fields. -/
private theorem keptOf_processBlockExecution {checks : SignatureChecks}
    {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} {bellatrix : .bellatrix ≤ fork}
    (computed : processBlockExecution config checks engine state body bellatrix = .ok after) :
    keptOf after = keptOf state := by
  refine processBlockExecution_of_writes (fun s t => keptOf t = keptOf s) rfl
    (fun one two => two.trans one) (fun ok => ?_) (fun _ _ => rfl) computed
  · refine processWithdrawals_of (fun s t => keptOf t = keptOf s) rfl (fun _ applied => ?_) ok
    refine applyExpectedWithdrawals_of_setters (fun s t => keptOf t = keptOf s) (fun _ => rfl)
      (fun one two => two.trans one) (fun withdrawn => ?_) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) applied
    rw [applyWithdrawal_eq withdrawn]
    rfl

/-- A block of Fulu that carries nothing but its payload. -/
private structure Plain (block : BeaconBlock preset fork) : Prop where
  proposerSlashings : block.body.proposerSlashings.data = #[]
  attesterSlashings : block.body.attesterSlashings.data = #[]
  attestations : block.body.attestations.data = #[]
  deposits : ∀ before : fork < .hegota, (block.body.deposits before).data = #[]
  exits : block.body.exits = #[]
  changes : ∀ capella : .shapella ≤ fork ∧ fork < .pq,
    (block.body.blsToExecutionChanges capella).data = #[]
  requests : ∀ electra : .pectra ≤ fork ∧ fork < .glamsterdam,
    (block.body.executionRequests electra).deposits.data = #[] ∧
      (block.body.executionRequests electra).withdrawals.data = #[] ∧
      (block.body.executionRequests electra).consolidations.data = #[]
  syncBits : ∀ altair : .altair ≤ fork ∧ fork < .pq,
    ∀ bit ∈ (block.body.syncAggregate altair).syncCommitteeBits.bits.toList, bit = false
  syncSignature : ∀ altair : .altair ≤ fork ∧ fork < .pq,
    (block.body.syncAggregate altair).syncCommitteeSignature = Signatures.G2_POINT_AT_INFINITY

/-- The operations of a plain block change nothing. -/
private theorem operations_plain {checks : SignatureChecks} (fulu : .fusaka ≤ fork)
    (beforeGloas : fork < .glamsterdam) {input : BeaconState preset fork}
    {block : BeaconBlock preset fork} {parentSlot : Slot} (plain : Plain block) :
    processOperations config checks input block.body parentSlot = .ok input := by
  have gloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt beforeGloas
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) fulu
  have counted : ∀ before : fork < .hegota,
      expectedDepositCount input before = .ok (block.body.deposits before).data.size :=
    fun before => by rw [expectedDepositCount_of_fusaka fulu, plain.deposits before]; rfl
  obtain ⟨deposits, withdrawals, consolidations⟩ := plain.requests ⟨electra, beforeGloas⟩
  unfold processOperations
  simp only [gloas, ↓reduceDIte, counted, plain.proposerSlashings, plain.attesterSlashings,
    plain.attestations, plain.deposits, plain.exits, Array.foldlM_empty, ensure, ↓reduceIte, bind,
    Except.bind, pure, Except.pure]
  have changed : processBlsToExecutionChanges config checks input block.body = .ok input := by
    rw [processBlsToExecutionChanges, BeaconBlockBody.credentialChanges_eq_empty plain.changes]
    rfl
  rw [changed]
  simp only [electra, ↓reduceDIte, processExecutionRequests, deposits, withdrawals,
    consolidations, Array.foldlM_empty, bind, Except.bind, pure, Except.pure]

/-- A plain block of the proposer passes, when its reveal is valid and its payload passes. -/
private theorem block_passes [LawfulSszType (BeaconBlockBody preset fork)]
    -- Premise of the proposal step.
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] {checks : SignatureChecks}
    -- Premise of the proposal step.
    (fulu : .fusaka ≤ fork) (beforeGloas : fork < .glamsterdam)
    -- Premise of the proposal step.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {state : BeaconState preset fork} {block : BeaconBlock preset fork}
    {engine : ExecutionEngine preset fork} (plain : Plain block)
    -- Premise of the proposal step.
    (slot : block.slot = state.slot)
    -- Premise of the proposal step.
    (proposes : getBeaconProposerIndex state = .ok block.proposerIndex)
    -- Premise of the proposal step.
    (parent : hashTreeRoot state.latestBlockHeader = .ok block.parentRoot)
    -- Premise of the proposal step.
    {validator : Validator} (found : getValidator state block.proposerIndex = .ok validator)
    -- Premise of the proposal step.
    (unslashed : validator.slashed = false)
    -- Premise of the proposal step.
    (fresh : state.latestBlockHeader.slot < state.slot)
    -- Premise of the proposal step.
    (votesRoom : ∀ before : fork < .hegota, (state.eth1DataVotes before).data.size <
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- Premise of the proposal step.
    (periodFits :
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- Premise of the proposal step.
    (reveal : ∀ s : BeaconState preset fork, s.forkVersions = state.forkVersions →
      s.genesisValidatorsRoot = state.genesisValidatorsRoot → s.slot = state.slot →
        randaoRevealValid config checks s block.body validator = .ok true)
    -- Premise of the proposal step.
    (executes : ∀ headed, processBlockHeader state block = .ok headed →
      ∀ bellatrix : .bellatrix ≤ fork, ∃ executed,
        processBlockExecution config checks engine headed block.body bellatrix = .ok executed)
    -- Premise of the proposal step.
    (rooted : ∃ root, getBlockRootAtSlot state (Uint64.saturatingSub state.slot 1) = .ok root)
    -- Premise of the proposal step.
    (rewarded : ∃ reward, syncParticipantReward state = .ok reward)
    -- Premise of the proposal step.
    (keys : ∀ during : .altair ≤ fork ∧ fork < .pq,
      ∀ pubkey ∈ (state.currentSyncCommittee during).value.pubkeys.toList,
        ∃ validator ∈ state.validators.data.toList, validator.pubkey = pubkey)
    (within : state.RegistryWithinLimit) (matched : BalancesMatch state) :
    -- Resulting proposal invariant.
    ∃ after, processBlock config checks engine state block = .ok after := by
  have gloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt beforeGloas
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) fulu
  have beforeHeze : fork < .hegota := Nat.lt_of_lt_of_le beforeGloas (by decide)
  have altair : .altair ≤ fork ∧ fork < .pq :=
    ⟨Nat.le_trans (by decide) fulu, Nat.lt_of_lt_of_le beforeGloas (by decide)⟩
  have nonzero : preset.EPOCHS_PER_HISTORICAL_VECTOR ≠ 0 := by
    intro zero
    rw [zero] at apart
    simp at apart
  obtain ⟨headed, headerOk⟩ := processBlockHeader_honest slot proposes parent found unslashed fresh
    (BeaconBlockBody.sized_of_lt beforeGloas block.body)
  have headedKept : keptOf headed = keptOf state := by
    obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headerOk
    rfl
  obtain ⟨executed, executedOk⟩ := executes headed headerOk bellatrix
  have kept := (keptOf_processBlockExecution executedOk).trans headedKept
  have frame := (frame_processBlockHeader headerOk).trans (frame_processBlockExecution executedOk)
  simp only [keptOf, Prod.mk.injEq] at kept
  obtain ⟨slotE, validatorsE, rootsE, syncE, mixesE, lookE, votesE⟩ := kept
  have proposesE : getBeaconProposerIndex executed = .ok block.proposerIndex := by
    rw [getBeaconProposerIndex_congr slotE mixesE (fun _ => by rw [lookE])
      (by unfold getActiveValidatorIndicesChecked; rw [validatorsE])
      (fun _ _ => by rw [validatorsE])]
    exact proposes
  have foundE : getValidator executed block.proposerIndex = .ok validator := by
    unfold getValidator
    rw [validatorsE]
    exact found
  obtain ⟨revealed, randaoOk⟩ : ∃ after, processRandao config checks executed block.body =
      .ok after := by
    unfold processRandao getRandaoMix readCircular writeCircularRooted
    simp only [liftAccessor, proposesE, foundE,
      reveal executed frame.forkVersions frame.genesisValidatorsRoot slotE, Except.mapError, bind,
      Except.bind, pure, Except.pure, ensure, ↓reduceIte, nonzero, ↓reduceDIte]
    exact ⟨_, rfl⟩
  obtain ⟨_, revealedEq⟩ := processRandao_eq randaoOk
  obtain ⟨input, eth1Ok⟩ := processEth1Data_room beforeHeze (state := revealed)
    (body := block.body) (by
      rw [revealedEq]
      show (executed.eth1DataVotes beforeHeze).data.size < _
      rw [votesE]
      exact votesRoom beforeHeze) periodFits
  have rest := (processEth1Data_eq eth1Ok).2.2
  have started : stateBeforeOperations config checks engine state block = .ok input := by
    simp only [stateBeforeOperations, bind_ok_iff, gloas, bellatrix, beforeHeze, ↓reduceDIte]
    exact ⟨state, rfl, headed, headerOk, executed, executedOk, revealed, randaoOk, eth1Ok⟩
  have frameI := (frame.trans (frame_processRandao randaoOk)).trans (frame_processEth1Data eth1Ok)
  subst revealedEq
  have validatorsI : input.validators = state.validators :=
    (congrArg BeaconState.validators rest).trans validatorsE
  have rootsI : input.blockRoots = state.blockRoots :=
    (congrArg BeaconState.blockRoots rest).trans rootsE
  have syncI : input.currentSyncCommittee = state.currentSyncCommittee :=
    (congrArg BeaconState.currentSyncCommittee rest).trans syncE
  obtain ⟨after, done⟩ := processSyncAggregate_none (config := config) (checks := checks)
    (state := input) altair (plain.syncBits altair) (plain.syncSignature altair)
    (by
      obtain ⟨root, ok⟩ := rooted
      refine ⟨root, ?_⟩
      rw [← ok]
      unfold getBlockRootAtSlot
      rw [frameI.slot, rootsI])
    (by
      obtain ⟨reward, ok⟩ := rewarded
      exact ⟨reward, by
        rw [← ok]
        refine BlockLedger.syncParticipantReward_congr ?_
        unfold getTotalActiveBalance getActiveValidatorIndicesChecked getTotalBalance
          getCurrentEpoch
        rw [frameI.slot, validatorsI]⟩)
    (by rw [syncI, validatorsI]; exact keys altair)
    (by unfold BeaconState.RegistryWithinLimit at within ⊢; rw [validatorsI]; exact within)
    (frameI.balancesMatch matched)
  refine ⟨after, ?_⟩
  unfold processBlock
  simp only [altair, and_self, ↓reduceDIte, processBlockAltair, bind_ok_iff]
  exact ⟨input, started, input, operations_plain fulu beforeGloas plain, done⟩

end Steps

end

section

open EthLib EthLib.Consensus Base Uint64

section Facts

variable {fork : Fork}

/-- On mainnet the reward of a sync committee member has a value, within the budget. -/
private theorem reward_exists {state : BeaconState Preset.mainnet fork}
    (within : state.RegistryWithinLimit) (light : effectiveBalanceSum state ≤ 2 ^ 57) :
    ∃ reward, syncParticipantReward state = .ok reward := by
  have increment : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat = 10 ^ 9 := by decide
  have factor : Preset.mainnet.BASE_REWARD_FACTOR.toNat = 64 := by decide
  obtain ⟨total, totalOk, low, bounded⟩ := getTotalActiveBalance_exists_ok within
    (Nat.lt_of_le_of_lt light (by decide))
  obtain ⟨per, perOk, perLe⟩ := getBaseRewardPerIncrement_le (preset := Preset.mainnet)
    (by decide) (by decide) low
  have small : per.toNat ≤ 2023908 := by
    refine perLe.trans ?_
    rw [increment, factor]
    have root : 31622 ≤ (10 ^ 9 : Nat).sqrt := Nat.le_sqrt.mpr (by decide)
    exact (Nat.div_le_div_left root (by decide)).trans (by decide)
  have totalLe : total.toNat ≤ 2 ^ 57 := by
    rcases bounded with rfl | le
    · rw [increment]
      decide
    · exact le.trans light
  have many : (total / Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT).toNat ≤ 144115189 := by
    rw [UInt64.toNat_div, increment]
    omega
  have product := Nat.mul_le_mul small many
  have baseFits : per.toNat * (total / Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT).toNat <
      2 ^ 64 := by omega
  have weightedFits : (per * (total / Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT)).toNat *
      SYNC_REWARD_WEIGHT.toNat < 2 ^ 64 := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt baseFits, show SYNC_REWARD_WEIGHT.toNat = 2 from rfl]
    omega
  simp only [syncParticipantReward, bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff]
  exact ⟨_, total, totalOk, per, perOk, _,
    Uint64.divChecked_ok_iff.mpr ⟨by decide, UInt64.toNat_div _ _⟩, _,
    Uint64.mulChecked_of_lt baseFits, _, Uint64.mulChecked_of_lt weightedFits, _,
    Uint64.divChecked_ok_iff.mpr ⟨by decide, UInt64.toNat_div _ _⟩, _,
    Uint64.divChecked_ok_iff.mpr ⟨by decide, UInt64.toNat_div _ _⟩,
    Uint64.divChecked_ok_iff.mpr ⟨by decide, UInt64.toNat_div _ _⟩⟩

/-- After genesis, a state holds the block root of the slot before its own. -/
private theorem previous_root {state : BeaconState Preset.mainnet fork} (positive : 0 <
    state.slot.toNat)
    (room : state.slot.toNat + 8192 < 2 ^ 64) :
    ∃ root, getBlockRootAtSlot state (Uint64.saturatingSub state.slot 1) = .ok root := by
  have ring : Preset.mainnet.SLOTS_PER_HISTORICAL_ROOT.toNat = 8192 := by decide
  have before : (Uint64.saturatingSub state.slot 1).toNat = state.slot.toNat - 1 := by
    rw [Uint64.toNat_saturatingSub]
    rfl
  have read : ∃ root, readCircular state.blockRoots.elements
      (Uint64.saturatingSub state.slot 1) = .ok root := by
    unfold readCircular
    split
    · rename_i zero
      exact absurd zero (by decide)
    · exact ⟨_, rfl⟩
  obtain ⟨root, readOk⟩ := read
  exact ⟨root, getBlockRootAtSlot_ok_iff.mpr ⟨by omega, by omega, by omega, readOk⟩⟩

end Facts

end

section

open EthLib EthLib.Consensus Base Uint64 Serialization.Ssz

section Reveal

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- The reveal check reads only the fork versions, the genesis root and the slot of a state. -/
private theorem reveal_congr (beforePq : fork < .pq) {left right : BeaconState preset fork}
    (versions : left.forkVersions = right.forkVersions)
    (genesis : left.genesisValidatorsRoot = right.genesisValidatorsRoot)
    (slot : left.slot = right.slot) (body : BeaconBlockBody preset fork) (proposer : Validator) :
    randaoRevealValid config checks left body proposer =
      randaoRevealValid config checks right body proposer := by
  rw [randaoRevealValid_of_lt_pq beforePq, randaoRevealValid_of_lt_pq beforePq]
  unfold getDomain getCurrentEpoch
  rw [versions, genesis, slot]

end Reveal

section Block

open Models Models.Ffg NodeCatchesUp

variable {preset : Preset} {fork : Fork} {config : Config} {store : Store preset}

/-- A block on a held state, after the finalized epoch starts, passes the checks of the store. -/
private theorem tip_valid (electra : .pectra ≤ fork) (gloas : fork < .glamsterdam)
    -- Premise of the proposal step.
    (consensus : fork.consensus = fork)
    {tip : Root} {state after : BeaconState preset fork}
    -- Premise of the proposal step.
    (stored : store.blockStates[tip]? = some ⟨fork, state⟩)
    -- Premise of the proposal step.
    {current : Slot} (currentOk : store.getCurrentSlot config = .ok current)
    -- Premise of the proposal step.
    (window : ∀ next ∈ config.nextConsensusFork fork,
      current.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- Premise of the proposal step.
    (finalRead : store.getCheckpointBlock fork tip store.finalizedCheckpoint.epoch =
      .ok store.finalizedCheckpoint.root)
    {finalSlot : Slot}
    -- Premise of the proposal step.
    (finalOk : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalSlot)
    {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork} {root : Root}
    -- Premise of the proposal step.
    (inTime : signed.message.slot ≤ current) (onTip : signed.message.parentRoot = tip)
    -- Premise of the proposal step.
    (above : finalSlot < signed.message.slot)
    -- Premise of the proposal step.
    (available : validateDataAvailability config sources signed.message root = .ok ())
    -- Premise of the proposal step.
    (accepted : stateTransition config .bls sources.engine state signed true = .ok after)
    -- Premise of the proposal step.
    (allowed : attesterSlashingsAllowed config signed.message = true) :
    -- Resulting proposal invariant.
    store.validateOnBlock config .bls sources signed root = .ok after := by
  have forked : store.forkedBlockState tip = .ok ⟨fork, state⟩ :=
    Store.forkedBlockState_ok_iff.mpr stored
  have late : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt gloas
  have payload : store.validateParentPayload signed.message = .ok () := by
    unfold Store.validateParentPayload
    rw [ite_eq_right late]
    rfl
  have across : stateTransitionAcross config .bls sources.engine ⟨fork, state⟩ signed true =
      .ok after := by
    rw [stateTransitionAcross_of_before consensus fun next scheduled =>
      (UInt64.le_iff_toNat_le.mp inTime).trans_lt (window next scheduled)]
    exact accepted
  have notBellatrix : fork ≠ .bellatrix := by
    rintro rfl
    exact absurd electra (by decide)
  have notFuture : ¬ current < signed.message.slot := UInt64.not_lt.mpr inTime
  have notOld : ¬ signed.message.slot ≤ finalSlot :=
    UInt64.not_le.mpr above
  unfold Store.validateOnBlock
  simp only [onTip, forked, payload, currentOk, notFuture, finalOk, notOld, finalRead, available,
    allowed, across, notBellatrix, bind, Except.bind, pure, Except.pure, Except.mapError, ne_eq,
    not_true_eq_false, ↓reduceIte, ↓reduceDIte]

/-- A block with no operation spends nothing and is within the mainnet limits. -/
private theorem plain_spends {fork : Fork} (electra : .pectra ≤ fork) (gloas : fork < .glamsterdam)
    {block : BeaconBlock Preset.mainnet fork} (plain : Plain block) :
    BlockBounded BlockLimits.mainnet block.body ∧
      ∀ spent : ChainSpend, spent + blockSpend block.body = spent := by
  have late : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt gloas
  have heze : fork < .hegota := Nat.lt_trans gloas (by decide)
  obtain ⟨deposits, withdrawals, consolidations⟩ := plain.requests ⟨electra, gloas⟩
  have amount : blockDepositAmount block.body = 0 := by
    simp [blockDepositAmount, late, heze, electra, plain.deposits heze, deposits]
  have joins : blockDepositCount block.body = 0 := by
    simp [blockDepositCount, gloas, plain.deposits heze]
  have load : blockLoadBound block.body = 0 := by
    simp [blockLoadBound, joins, blockRequestCount, late, electra, deposits, consolidations]
  have slashings : blockSlashingCount block.body = 0 := by
    simp [blockSlashingCount, plain.proposerSlashings, plain.attesterSlashings]
  have requests : blockWithdrawalRequests block.body = [] := by
    simp [blockWithdrawalRequests, late, electra, withdrawals]
  refine ⟨⟨by omega, by omega, by omega, by omega, by rw [requests]; exact Nat.zero_le _⟩,
    fun spent => ?_⟩
  rw [show blockSpend block.body = 0 by rw [blockSpend, amount, load]; rfl]
  cases spent
  rfl

end Block

section Main

open Models Models.Ffg NodeCatchesUp NodeCatchesUp.NodeKeepsBlock

instance : NeZero Preset.mainnet.MAX_COMMITTEES_PER_SLOT.toNat := ⟨by decide⟩
instance : NeZero Preset.mainnet.MAX_COMMITTEES_PER_SLOT_PQ.toNat := ⟨by decide⟩

variable {fork : Fork} {anchorState : BeaconState Preset.mainnet fork}
  {anchorBlock : BeaconBlock Preset.mainnet fork} {store : Store Preset.mainnet}

/-- On mainnet at Fulu, the proposer of the current slot can always propose on its head, and the.

Node adds the block. -/
public theorem _root_.EthLib.Consensus.Store.proposer_can_propose_at_fulu
    -- Premise of the proposal step.
    (fulu : .fusaka ≤ fork) (gloas : fork < .glamsterdam) (consensus : fork.consensus = fork)
    -- The handlers built the store from the anchor, with real signature checks.
    (reached : store.ForwardReachableWith Config.mainnet .bls anchorState anchorBlock)
    -- The anchor state comes from a genesis state by slots, upgrades and blocks.
    {g : ForkedBeaconState Preset.mainnet} (genesis : Genesis Config.mainnet .bls g)
    (run : Run Config.mainnet .bls g ⟨fork, anchorState⟩)
    -- The anchor is the first block of an epoch, and its state has the header of its block.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- Premise of the proposal step.
    (boundary : isStartSlotAtEpoch Preset.mainnet anchorBlock.slot = .ok true)
    -- Premise of the proposal step.
    {bodyRoot : Root} (body : SszType.hashTreeRoot anchorBlock.body = .ok bodyRoot)
    -- Premise of the proposal step.
    (tied : anchorState.latestBlockHeader =
      { slot := anchorBlock.slot, proposerIndex := anchorBlock.proposerIndex,
        parentRoot := anchorBlock.parentRoot, stateRoot := Vector.replicate 32 0, bodyRoot })
    -- The anchor state keeps the facts of a chain, with the mainnet start, step and budget.
    {startEpoch count : Nat} (started : startEpoch ≤ 2 ^ 40)
    (holds : ChainHolds Config.mainnet (RunStart.mainnet startEpoch) BlockStep.mainnet (2 ^ 57)
      startEpoch count anchorState)
    (flags : TargetFlagsVoted Set.univ anchorState)
    -- The anchor has at most one deposit vote for each slot of its voting period so far.
    (few : ∀ before : fork < .hegota, (anchorState.eth1DataVotes before).data.size ≤
      anchorState.slot.toNat % (Preset.mainnet.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat *
        Preset.mainnet.SLOTS_PER_EPOCH.toNat) + 1)
    -- The present is in the fork, within 6500 epochs, and its shuffling is not before the anchor.
    {current : Slot} (clock : store.getCurrentSlot Config.mainnet = .ok current)
    -- Premise of the proposal step.
    (atFork : Config.mainnet.consensusForkAtEpoch
      (computeEpochAtSlot Preset.mainnet current) = fork)
    -- Premise of the proposal step.
    (early : ∀ next ∈ Config.mainnet.nextConsensusFork fork,
      current.toNat < next.2.toNat * Preset.mainnet.SLOTS_PER_EPOCH.toNat)
    -- Premise of the proposal step.
    (within : current.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + 6500)
    -- Premise of the proposal step.
    {dependent : Slot} (dependentOk : computeShufflingDependentSlot Preset.mainnet
      (computeEpochAtSlot Preset.mainnet current) = .ok dependent)
    -- Premise of the proposal step.
    (anchorLe : anchorBlock.slot ≤ dependent)
    -- Each held block is before the current slot, within the mainnet limits, with a state root.
    --
    -- And none is the parent of the anchor.
    (stored : ∀ (root : Root) (block : BeaconBlock Preset.mainnet fork),
      store.blocks[root]? = some ⟨fork, block⟩ → root ≠ anchorBlock.parentRoot ∧
        block.slot < current ∧
        block.stateRoot ≠ Vector.replicate 32 0 ∧
        (block ≠ anchorBlock → BlockBounded BlockLimits.mainnet block.body))
    -- The chain to a held state spends at most the mainnet allowance, and on the empty slots after.
    --
    -- It the signers hold at most the active balance and the random draws end.
    (kept : ∀ (root : Root) (state : BeaconState Preset.mainnet fork),
      store.blockStates[root]? = some ⟨fork, state⟩ →
        (∀ count spent, ChainReaches Config.mainnet .bls BlockLimits.mainnet ⟨fork, anchorState⟩
          count spent ⟨fork, state⟩ → spent ≤ BlockStep.mainnet.allowance) ∧
        SignersAtEnds Config.mainnet .bls ⟨fork, state⟩ (current.toNat - state.slot.toNat) ∧
        DrawsEnd Config.mainnet .bls ⟨fork, state⟩ (current.toNat - state.slot.toNat))
    -- The store holds the state of its justified checkpoint, has a viable block and a finality.
    {justified : BeaconState Preset.mainnet fork}
    -- Premise of the proposal step.
    (justifiedHeld : store.checkpointState store.justifiedCheckpoint = .ok ⟨fork, justified⟩)
    -- Premise of the proposal step.
    (viable : store.getFilteredNodeTree Config.mainnet fork ≠ .ok [])
    -- Premise of the proposal step.
    (past : store.finalizedCheckpoint.epoch ≠ GENESIS_EPOCH) :
    -- The node has a head, whose state goes through the empty slots and names a proposer.
    ∃ (head : ForkChoiceNode) (state slotted : BeaconState Preset.mainnet fork)
      (proposer : ValidatorIndex) (validator : Validator),
      store.getHead Config.mainnet fork = .ok head ∧
      store.blockStates[head.root]? = some ⟨fork, state⟩ ∧
      processSlots Config.mainnet .bls state current = .ok slotted ∧
      getBeaconProposerIndex slotted = .ok proposer ∧
      getValidator slotted proposer = .ok validator ∧
      -- Unless it is slashed, or the active balance is at most 1.5 ETH:
      (validator.slashed = false →
        (∀ total, getTotalActiveBalance slotted = .ok total →
          3 * Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 * total.toNat) →
        -- take the honest block of the library for this state, with no attestation in it,
        ∀ (sources : BlockSources Preset.mainnet fork) (key : Cryptography.Bls.Signatures.SecretKey)
          (vrfSeed : Bytes32) (block : BeaconBlock Preset.mainnet fork),
          HonestBlock Config.mainnet slotted key vrfSeed block →
          block.body.attestations.data = #[] →
          -- with a valid reveal, and a payload that passes the payload step.
          randaoRevealValid Config.mainnet .bls slotted block.body validator = .ok true →
          (∀ headed, processBlockHeader slotted block = .ok headed →
            ∀ bellatrix : .bellatrix ≤ fork, ∃ executed, processBlockExecution Config.mainnet
              .bls sources.engine headed block.body bellatrix = .ok executed) →
          -- Then the block builds on the head, it runs, and its state root exists.
          block.parentRoot = head.root ∧ ∃ after stateRoot,
            processBlock Config.mainnet .bls sources.engine slotted block = .ok after ∧
            SszType.hashTreeRoot after = .ok stateRoot ∧
            -- Signed with that state root, and with its data available, the node adds it.
            ∀ (signed : SignedBeaconBlock Preset.mainnet fork) (root : Root),
              signed.message = { block with stateRoot } →
              SszType.hashTreeRoot signed.message = .ok root →
              verifyBlockSignature Config.mainnet .bls slotted signed = .ok true →
              validateDataAvailability Config.mainnet sources signed.message root = .ok () →
              ∃ added, store.onBlock Config.mainnet .bls sources signed = .ok added) := by
  have bounded := fun root block found => (stored root block found).2.2.2
  have nonzero := fun root block found => (stored root block found).2.2.1
  have open_ := fun root block found => (stored root block found).2.1
  have allowance := fun root state found => (kept root state found).1
  have signers := fun root state found => (kept root state found).2.1
  have draws := fun root state found => (kept root state found).2.2
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) fulu
  have beforePq : fork < .pq := Nat.lt_trans gloas (by decide)
  have reachable := reached.reachable
  have unknown : store.blocks[anchorBlock.parentRoot]? = none := by
    cases found : store.blocks[anchorBlock.parentRoot]? with
    | none => rfl
    | some forked =>
      obtain ⟨block, rfl⟩ := reachable.block_of_fork found
      exact absurd rfl (stored _ _ found).1
  have forward := reached.forwardReachable
  have slots : 0 < Config.mainnet.SLOT_DURATION_MS := by decide
  have length : Preset.mainnet.SLOTS_PER_EPOCH.toNat = 32 := by decide
  have currentLt := current.toNat_lt
  obtain ⟨advance, chains, head, headOk⟩ := slots_and_head gloas consensus reached
    (anchorSlot ▸ UInt64.le_refl _) boundary unknown started holds clock early within bounded
    allowance signers draws justifiedHeld
  -- The block and the state of the head.
  obtain ⟨headBlock, headKnown⟩ := Store.getHead_known headOk
  obtain ⟨tipBlock, rfl⟩ := reachable.block_of_fork headKnown
  obtain ⟨state, held, -⟩ := reached.blockStatesFromParents headKnown
  have header : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot := by
    rw [tied]
    exact ⟨rfl, rfl, rfl, body⟩
  obtain ⟨tipSlot, headerSlot, headerProposer, headerParent, headerBody⟩ :=
    reachable.blockState_latestBlockHeader anchorSlot header headKnown held
  have tipOpen := UInt64.lt_iff_toNat_lt.mp (open_ _ _ headKnown)
  have later : state.slot < current := tipSlot ▸ open_ _ _ headKnown
  obtain ⟨slotted, advanced⟩ := advance _ _ _ held later (UInt64.le_refl _)
  have atSlot := (processSlots_slot advanced).2
  -- The run from genesis to the state at the current slot.
  obtain ⟨current', clock', -, statesLe⟩ :=
    forward.slots_le_current slots (anchorSlot ▸ UInt64.le_refl _)
  obtain rfl : current = current' := Except.ok.inj (clock.symm.trans clock')
  obtain ⟨toHead⟩ := reachable.nonempty_run_of_blockState reached.blockStatesFromParents
    (fun next scheduled _ _ found =>
      (UInt64.le_iff_toNat_le.mp (statesLe _ _ found)).trans_lt (early next scheduled)) held
  obtain ⟨toSlot⟩ := run_of_processSlots advanced early
  have whole := (run.append toHead).append toSlot
  obtain ⟨proposer, proposes, registered⟩ :=
    whole.getBeaconProposerIndex_ok (by decide) genesis fulu
  obtain ⟨validator, found⟩ : ∃ validator, getValidator slotted proposer = .ok validator :=
    ⟨_, getValidator_eq_ok_iff.mpr (Array.getElem?_eq_getElem registered)⟩
  refine ⟨head, state, slotted, proposer, validator, headOk, held, advanced, proposes, found, ?_⟩
  intro unslashed large sources key vrfSeed block honest noVotes reveal executes
  have blockSlot : block.slot = current := honest.slot.trans atSlot
  have blockProposer : block.proposerIndex = proposer :=
    Except.ok.inj (honest.proposer.symm.trans proposes)
  have noDeposits : ∀ before : fork < .hegota, (block.body.deposits before).data = #[] := by
    intro before
    have counted := honest.deposits before
    rw [expectedDepositCount_of_fusaka fulu] at counted
    exact Array.eq_empty_of_size_eq_zero (Except.ok.inj counted).symm
  -- The state at the current slot keeps the facts of a chain.
  obtain ⟨number, spent, reaches⟩ := chains _ _ held
  have spentLe := allowance _ _ held _ _ reaches
  have ahead := UInt64.lt_iff_toNat_lt.mp later
  have conditions := (chainConditions_mainnet started).spend spentLe
  have parentHolds := ChainHolds.of_chainReaches (chainConditions_mainnet started) (Nat.le_refl _)
    (blockStep_covers_mainnet startEpoch) (by decide) (by decide) (by decide) holds reaches
    spentLe ((Nat.div_le_div_right ahead.le).trans within)
  have across : processSlotsAcross Config.mainnet .bls ⟨fork, state⟩ current =
      .ok ⟨fork, slotted⟩ := by
    rw [processSlotsAcross_of_before early, advanced]
    rfl
  have far : Config.mainnet.PQ_FORK_EPOCH.toNat = 2 ^ 64 - 1 := by decide
  obtain ⟨-, advancedAcross⟩ := processSlotsAcross_ok_iff.mp across
  have slottedHolds := ChainHolds.of_advanceSlotsAcross conditions (Nat.le_refl _) _ parentHolds
    (by dsimp only; rw [Nat.add_sub_cancel' ahead.le]; exact within)
    (fun steps below => signers _ _ held steps (by dsimp only at below ⊢; omega))
    (.of_lt_pq (by dsimp only; rw [Nat.add_sub_cancel' ahead.le, far]; omega)) advancedAcross
  have light : effectiveBalanceSum slotted ≤ 2 ^ 57 :=
    budgeted conditions slottedHolds (by rw [atSlot]; exact within)
  have registry : slotted.RegistryWithinLimit :=
    BeaconState.registryWithinLimit_of_lt gloas slotted
  -- The latest header is that of the head block, whose root is the head.
  have unfilled : state.latestBlockHeader.stateRoot = Vector.replicate 32 0 := by
    by_cases same : tipBlock = anchorBlock
    · obtain ⟨kept, keptFound, isAnchor, -⟩ := reachable.blockStatesFromParents headKnown
      simp only [held, Option.some.injEq, ForkedBeaconState.mk.injEq, heq_eq_eq, true_and]
        at keptFound
      rw [keptFound, isAnchor same, tied]
    · obtain ⟨-, -, bodyRoot, -, header⟩ := reachable.blockState_header headKnown held same
      rw [header]
  have filled := processSlots_latestBlockHeader_of_zero unfilled
    (reachable.blockState_root headKnown held) (nonzero _ _ headKnown) advanced
  have parentHead : SszType.hashTreeRoot slotted.latestBlockHeader = .ok head.root := by
    rw [filled]
    have rooted := (BeaconBlock.hashTreeRoot_header headerBody).trans (reachable.root headKnown)
    simp only [headerSlot, headerProposer, headerParent]
    exact rooted
  have blockParent : block.parentRoot = head.root :=
    Except.ok.inj (honest.parent.symm.trans parentHead)
  have fresh : slotted.latestBlockHeader.slot < slotted.slot := by
    rw [filled, atSlot]
    exact headerSlot ▸ tipSlot ▸ later
  -- The deposit votes have room, and each key of the sync committee is registered.
  have votes := (EthLibEth1VoteRoom.votes_room (by decide) (by decide) (by decide)
    (fun before => by
      dsimp only
      rw [ite_eq_left (by rw [tied]; exact anchorSlot)]
      exact few before)
    (by dsimp only; rw [tied]; exact anchorSlot ▸ UInt64.le_refl _)
    toHead.chainSteps).2.2 current _ across
  have altair : .altair ≤ fork ∧ fork < .pq := ⟨Nat.le_trans (by decide) fulu, beforePq⟩
  have plain : Plain block := ⟨honest.proposerSlashings, honest.attesterSlashings, noVotes,
    noDeposits, honest.voluntaryExits, honest.changes, honest.requests, honest.syncBits,
    honest.syncSignature⟩
  subst blockProposer
  obtain ⟨after, processed⟩ := block_passes (config := Config.mainnet) (checks := .bls)
    (engine := sources.engine) fulu gloas (by decide) plain (blockSlot.trans atSlot.symm) proposes
    honest.parent found unslashed fresh (fun before => (votes before).1) (by decide)
    (fun s versions root slot => (reveal_congr beforePq versions root slot _ _).trans reveal)
    executes
    (previous_root (by rw [atSlot]; omega) (by
      have bound : slotted.slot.toNat / 32 ≤ 2 ^ 40 + 6500 := by
        rw [atSlot, ← length]
        omega
      omega))
    (reward_exists registry light)
    (fun during key member => by
      have known := (whole.syncCommittee_keys genesis during).1 key member
      obtain ⟨validator, listed, same⟩ := List.mem_map.mp known
      exact ⟨validator, listed, same⟩)
    registry slottedHolds.invariant.balancesMatch
  obtain ⟨stateRoot, rooted⟩ := SszType.hashTreeRoot_total (BeaconState.sized_of_lt gloas after)
  refine ⟨blockParent, after, stateRoot, processed, rooted, ?_⟩
  intro signed root message hash signature available
  have processedSigned : processBlock Config.mainnet .bls sources.engine slotted signed.message =
      .ok after := by
    rw [message, processBlock_stateRoot]
    exact processed
  have signedSlot : signed.message.slot = current := by rw [message]; exact blockSlot
  have applied : applySignedBlock Config.mainnet .bls sources.engine slotted signed true =
      .ok after := applySignedBlock_eq_result
    { signatureOk := fun _ => signature, processed := after, processedOk := processedSigned,
      rootOk := fun _ => by rw [message]; exact rooted }
  have accepted : stateTransition Config.mainnet .bls sources.engine state signed true =
      .ok after := by
    simp only [stateTransition, signedSlot, advanced, bind, Except.bind]
    exact applied
  -- The finalized epoch starts before the current slot.
  have epochOk : store.getCurrentStoreEpoch Config.mainnet =
      .ok (computeEpochAtSlot Preset.mainnet current) := by
    simp [Store.getCurrentStoreEpoch, clock, bind, Except.bind, pure, Except.pure]
  have anchorState_le : anchorState.slot.toNat ≤ state.slot.toNat :=
    UInt64.le_iff_toNat_le.mp toHead.slot_le
  have finalLt : store.finalizedCheckpoint.epoch.toNat * 32 < current.toNat := by
    have epochNat : (computeEpochAtSlot Preset.mainnet current).toNat = current.toNat / 32 := by
      rw [computeEpochAtSlot, UInt64.toNat_div, length]
    rcases forward.finalized_add_two_le_or_anchor holds.invariant slots epochOk with two | first
    · rw [epochNat] at two
      omega
    · have := UInt64.le_iff_toNat_le.mp first
      rw [getCurrentEpoch_toNat, length] at this
      omega
  obtain ⟨finalSlot, finalOk⟩ : ∃ finalSlot, computeStartSlotAtEpoch Preset.mainnet
      store.finalizedCheckpoint.epoch = .ok finalSlot :=
    ⟨store.finalizedCheckpoint.epoch * Preset.mainnet.SLOTS_PER_EPOCH,
      computeStartSlotAtEpoch_ok_iff.mpr ⟨by rw [length]; omega, by
        rw [UInt64.toNat_mul, length]
        omega⟩⟩
  have above : finalSlot < signed.message.slot := by
    rw [signedSlot, UInt64.lt_iff_toNat_lt, (computeStartSlotAtEpoch_ok_iff.mp finalOk).2, length]
    exact finalLt
  have valid := tip_valid electra gloas consensus held clock early
    ((Store.getHead_finalized headOk viable).resolve_left past) finalOk
    (signedSlot ▸ UInt64.le_refl _) (by rw [message]; exact blockParent) above available accepted
    (by simp [attesterSlashingsAllowed, message, honest.attesterSlashings])
  obtain ⟨small, free⟩ := plain_spends electra gloas plain
  have sameBody : signed.message.body = block.body := by rw [message]
  exact finishes electra gloas consensus reached (anchorSlot ▸ UInt64.le_refl _) boundary unknown
    started holds flags clock atFork early within dependentOk anchorLe bounded allowance signers
    draws justifiedHeld hash valid (sameBody ▸ small) (sameBody ▸ free) (by
      rw [processBlock_getTotalActiveBalance processedSigned]
      exact large)

end Main

end


end EthLib.Consensus.ProposerCanPropose
