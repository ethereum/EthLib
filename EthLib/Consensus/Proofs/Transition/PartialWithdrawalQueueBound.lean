module

public import EthLib.Consensus.Proofs.Transition.PartialWithdrawalQueue
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.PayloadInputs
import EthLib.Consensus.Proofs.Transition.Slot
import EthLib.Consensus.Proofs.Transition.Upgrade
import EthLib.Consensus.Proofs.Transition.Withdrawals
import EthLib.Consensus.Transition.ForkBoundary

/-!
# The bound on the queue of pending partial withdrawals

From Gloas the queue is a progressive list, so its type has no limit ([EIP-7688]).

A withdrawal request still adds no partial withdrawal to a full queue ([EIP-7002], [EIP-7251]).

So a run whose first state has its queue within the limit keeps it within the limit.

[EIP-7002]: https://eips.ethereum.org/EIPS/eip-7002#consensus-layer
[EIP-7251]: https://eips.ethereum.org/EIPS/eip-7251#consensus-layer-1
[EIP-7688]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7688.md#converted-types
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-! ## Steps that keep the queue -/

section Same

variable {state after : BeaconState preset fork}

/-- Starting the exit of a validator keeps the queue. -/
theorem partialsSame_initiateValidatorExit {index : ValidatorIndex}
    (computed : initiateValidatorExit config state index = .ok after) :
    PartialsSame state after :=
  fun _ => pendingPartialWithdrawals_initiateValidatorExit computed

/-- Keeping the queue satisfies the laws of the epoch steps. -/
theorem partialsEpochFrameLaws : EpochFrameLaws (@PartialsSame preset fork) where
  refl := PartialsSame.refl
  trans := PartialsSame.trans
  setValidatorAt := fun set _ _ _ _ _ => .of_frame fun e => departureQueues_setValidatorAt e set
  increaseBalance := fun computed => .of_frame fun e => departureQueues_increase e computed
  decreaseBalance := fun computed => .of_frame fun e => departureQueues_decrease e computed
  initiateValidatorExit := partialsSame_initiateValidatorExit
  addValidatorToRegistry := fun computed _ =>
    .of_frame fun e => addValidator_departureQueues e computed
  eth1DataVotes _ _ := fun _ => rfl
  inactivityScores _ _ := fun _ => rfl
  slashings _ _ := fun _ => rfl
  randaoMixes _ _ := fun _ => rfl
  historicalRoots _ _ := fun _ => rfl
  historicalSummaries _ _ := fun _ => rfl
  participationRecords _ := fun _ => rfl
  pendingDeposits _ _ _ := fun _ => rfl
  pendingConsolidations _ _ := fun _ => rfl
  syncCommittees _ _ _ := fun _ => rfl
  proposerLookahead _ _ := fun _ => rfl
  ptcWindow _ _ := fun _ => rfl
  aggregationWindow _ _ := fun _ => rfl

/-- From Altair, the epoch transition keeps the queue. -/
theorem partialsSame_processEpoch (altair : .altair ≤ fork)
    (computed : processEpoch config checks state = .ok after) : PartialsSame state after := by
  rw [processEpoch_of_altair altair] at computed
  obtain ⟨justified, rooted, justifiedOk, head, tail⟩ :=
    partialsEpochFrameLaws.processEpochAltair_rotationSplit
      (fun _ ok => by rw [processBuilderPendingPayments_eq ok]; exact fun _ => rfl) computed
  exact (PartialsSame.of_frame fun e => justification_departureQueues e justifiedOk).trans <|
    head.trans <|
    (show PartialsSame rooted (processParticipationFlagUpdates rooted altair) from
      fun _ => rfl).trans tail

/-- From Altair, one slot keeps the queue, also when it ends an epoch and runs its transition. -/
theorem partialsSame_advanceSlot (altair : .altair ≤ fork)
    (computed : advanceSlot config checks state = .ok after) : PartialsSame state after := by
  intro electra
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases run.epochedOk
  · rw [cachedEq] at epochedOk
    exact partialsSame_processEpoch altair epochedOk electra
  · rw [AdvanceSlotRun.result, same, cachedEq]

/-- Slashing a validator keeps the queue. -/
theorem slashValidator_partialsSame {index : ValidatorIndex}
    {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config state index whistleblower = .ok after) :
    PartialsSame state after := by
  intro electra
  obtain ⟨exited, exitedOk, frame⟩ := slashValidator_departureQueues electra ok
  exact (pendingPartialWithdrawals_eq_of_queues (congrArg (·.2.2.2.2) frame)).trans
    (partialsSame_initiateValidatorExit exitedOk electra)

/-- A consolidation request keeps the queue. -/
theorem consolidationRequest_partialsSame {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (ok : processConsolidationRequest config state electra request = .ok after) :
    PartialsSame state after := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, -, switched⟩ | ⟨_, _, _, _, -, queued⟩
  · exact PartialsSame.refl _
  · exact .of_frame fun e => switchToCompounding_departureQueues e switched
  · intro e
    obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
    obtain ⟨_, written⟩ := setValidator_ok run.writtenOk
    rw [ConsolidationRun.result, written]
    rfl

end Same

/-! ## Steps that keep the queue within its limit -/

variable {s t u : BeaconState preset fork} {electra : .pectra ≤ fork}

/-- If the queue of `s` is within the limit, so is that of `t`. -/
private def PendingPartialsKept (electra : .pectra ≤ fork)
    (s t : BeaconState preset fork) : Prop :=
  (s.pendingPartialWithdrawals electra).data.size ≤ preset.PENDING_PARTIAL_WITHDRAWALS_LIMIT.toNat →
  (t.pendingPartialWithdrawals electra).data.size ≤ preset.PENDING_PARTIAL_WITHDRAWALS_LIMIT.toNat

/-- A state keeps its own queue within the limit. -/
private theorem pendingPartialsKept_refl (a : BeaconState preset fork) :
    PendingPartialsKept electra a a := id

/-- Two steps that keep the queue within the limit compose. -/
private theorem pendingPartialsKept_trans (first : PendingPartialsKept electra s t)
    (second : PendingPartialsKept electra t u) : PendingPartialsKept electra s u :=
  fun fits => second (first fits)

/-- A step that keeps the queue keeps it within the limit. -/
private theorem pendingPartialsKept_of_same (same : PartialsSame s t) :
    PendingPartialsKept electra s t := by
  unfold PendingPartialsKept
  rw [same electra]
  exact id

/-- A withdrawal request appends a partial withdrawal only to a queue below the limit. -/
private theorem pendingPartialsKept_withdrawalRequest {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config s electra request = .ok t) :
    PendingPartialsKept electra s t := by
  intro fits
  rcases withdrawalRequest_cases_owed computed with
    rfl | ⟨_, _, _, exitOk⟩ | ⟨_, _, _, partialAmount, _, _, part⟩
  · exact fits
  · exact pendingPartialsKept_of_same (partialsSame_initiateValidatorExit exitOk.2) fits
  rcases Nat.eq_or_lt_of_le fits with full | room
  -- On a full queue a request that is not a full exit leaves the state as it is.
  · simp [processWithdrawalRequest, full, partialAmount, pure, Except.pure] at computed
    subst t
    exact fits
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok] at part
  obtain ⟨_, _, _, _, part⟩ := part
  split at part
  · simp only [bind_ok_iff, liftAccessor_ok, pure, Except.pure, Except.ok.injEq] at part
    obtain ⟨⟨_, _⟩, churn, _, _, _, pushed, rfl⟩ := part
    obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churn
    simp only [appendWithinLimit_data pushed, Array.size_push]
    exact room
  · cases part
    exact fits

/-- From Gloas, the step on the parent payload keeps the queue within the limit. -/
private theorem pendingPartialsKept_parentPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks s gloas body = .ok t) :
    PendingPartialsKept electra s t := by
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ |
    ⟨-, a, b, c, d, f, l, _, _, q, _, settled, deposits, withdrawals, consolidations, builders,
      leaving, -, exits, -, rfl⟩
  · exact pendingPartialsKept_refl _
  have start : PendingPartialsKept electra s a := by
    rw [settleParentPayment_eq settled]
    exact id
  have one := foldlM_ok_rel (PendingPartialsKept electra) pendingPartialsKept_refl
    pendingPartialsKept_trans (fun _ _ _ call => pendingPartialsKept_of_same
      (.of_frame fun e => depositRequest_departureQueues e call)) deposits
  have two := foldlM_ok_rel (PendingPartialsKept electra) pendingPartialsKept_refl
    pendingPartialsKept_trans (fun _ _ _ call => pendingPartialsKept_withdrawalRequest call)
    withdrawals
  have three := foldlM_ok_rel (PendingPartialsKept electra) pendingPartialsKept_refl
    pendingPartialsKept_trans
    (fun _ _ _ call => pendingPartialsKept_of_same (consolidationRequest_partialsSame call))
    consolidations
  have four := foldlM_ok_rel (PendingPartialsKept electra) pendingPartialsKept_refl
    pendingPartialsKept_trans (fun _ _ _ call => by
      obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders call
      exact id) builders
  have five := foldlM_ok_rel (PendingPartialsKept electra) pendingPartialsKept_refl
    pendingPartialsKept_trans (fun _ _ _ call => by
      obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders call
      exact id) leaving
  -- From PQ the voluntary exit requests run last, and each starts an exit or does nothing.
  have six := processParentVoluntaryExits_rel (PendingPartialsKept electra)
    pendingPartialsKept_refl pendingPartialsKept_trans (fun call => by
      rcases voluntaryExitRequest_cases call with rfl | ⟨_, _, _, exited⟩
      · exact pendingPartialsKept_refl _
      · exact pendingPartialsKept_of_same (partialsSame_initiateValidatorExit exited)) exits
  -- The PQ registrations in between leave the queue as it is.
  exact pendingPartialsKept_trans start
    (pendingPartialsKept_trans one
      (pendingPartialsKept_trans two
        (pendingPartialsKept_trans three
          (pendingPartialsKept_trans four (pendingPartialsKept_trans five six)))))

/-- The withdrawals of a block only remove entries from the front of the queue. -/
private theorem pendingPartialsKept_processWithdrawals {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (computed : processWithdrawals s capella payload = .ok t) :
    PendingPartialsKept electra s t := by
  rcases withdrawals_departureQueues electra computed with ⟨-, _, -, paid⟩ | ⟨-, -, rfl⟩
  · intro fits
    rw [pendingPartialWithdrawals_eq_of_queues (congrArg (·.2.2.2.2) paid)]
    simp only [updatePendingPartialWithdrawals, Array.size_extract]
    omega
  · exact pendingPartialsKept_refl _

/-- From Gloas, the operations of a block keep the queue within the limit. -/
private theorem pendingPartialsKept_processOperations (gloas : .glamsterdam ≤ fork)
    {body : BeaconBlockBody preset fork} {slot : Slot}
    (computed : processOperations config checks s body slot = .ok t) :
    PendingPartialsKept electra s t := by
  obtain ⟨r, rfl⟩ := processOperations_steps_of_gloas gloas computed
  rw [r.result_eq_changed]
  have proposerSlashings := foldlM_ok_rel (PendingPartialsKept electra) pendingPartialsKept_refl
    pendingPartialsKept_trans (fun _ _ _ call => pendingPartialsKept_of_same
      (slashValidator_partialsSame (slashValidator_of_processProposerSlashing call)))
    r.proposerSlashedOk
  have attesterSlashings := foldlM_ok_rel (PendingPartialsKept electra) pendingPartialsKept_refl
    pendingPartialsKept_trans (fun _ _ _ call =>
      foldlM_slashIfSlashable_rel (PendingPartialsKept electra) pendingPartialsKept_refl
        pendingPartialsKept_trans
        (fun _ _ slashed => pendingPartialsKept_of_same (slashValidator_partialsSame slashed))
        (foldlM_slashIfSlashable_of_processAttesterSlashing call))
    r.attesterSlashedOk
  have attestations := foldlM_ok_rel (PendingPartialsKept electra) pendingPartialsKept_refl
    pendingPartialsKept_trans (fun _ _ _ call => pendingPartialsKept_of_same
      (.of_frame fun e => attestation_departureQueues e call)) r.attestedOk
  have exits := foldlM_ok_rel (PendingPartialsKept electra) pendingPartialsKept_refl
    pendingPartialsKept_trans (fun _ _ _ call => pendingPartialsKept_of_same
      (partialsSame_initiateValidatorExit (processVoluntaryExit_initiates call)))
    r.exitedOk
  have changes := foldlM_ok_rel (PendingPartialsKept electra) pendingPartialsKept_refl
    pendingPartialsKept_trans (fun _ _ _ call => pendingPartialsKept_of_same
      (.of_frame fun e => credentials_departureQueues e call)) r.changedOk
  exact pendingPartialsKept_trans proposerSlashings
    (pendingPartialsKept_trans attesterSlashings
      (pendingPartialsKept_trans attestations (pendingPartialsKept_trans exits changes)))

/-- From Gloas, a block keeps the queue within the limit. -/
private theorem pendingPartialsKept_processBlock (gloas : .glamsterdam ≤ fork)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine s block = .ok t) :
    PendingPartialsKept electra s t := by
  obtain ⟨p, h, w, _, r, v, o, _, payload, header, withdrawals, bid, reveal, vote, skipped, ops,
    sync⟩ := processBlock_gloas_ok gloas computed
  have before : PendingPartialsKept electra s h := by
    obtain ⟨_, _, rfl⟩ := processBlockHeader_eq header
    exact pendingPartialsKept_parentPayload (t := p) payload
  have revealed : PendingPartialsKept electra w r := by
    obtain ⟨_, rfl⟩ := processRandao_eq reveal
    obtain ⟨_, rfl⟩ := processExecutionPayloadBid_eq bid
    exact id
  -- Before Heze the vote on the deposit contract keeps the queue; from Heze no step runs.
  have voted : PendingPartialsKept electra r v := by
    by_cases heze : Fork.hegota ≤ fork
    · rw [skipped heze]
      exact id
    · rw [← (processEth1Data_eq (vote (Nat.lt_of_not_le heze))).2.2]
      exact id
  -- Before PQ the sync aggregate keeps the queue; from PQ no step runs.
  have synced : PendingPartialsKept electra o t := by
    split at sync
    · obtain ⟨_, rfl⟩ := processSyncAggregate_eq sync
      exact id
    · cases sync
      exact id
  exact pendingPartialsKept_trans before
    (pendingPartialsKept_trans (pendingPartialsKept_processWithdrawals withdrawals)
      (pendingPartialsKept_trans revealed
        (pendingPartialsKept_trans voted
          (pendingPartialsKept_trans (pendingPartialsKept_processOperations gloas ops) synced))))

/-! ## Runs keep the queue within its limit -/

/-- From Gloas, the queue of a state is within the limit.

Before Gloas its type bounds it. -/
private def ForkedPartialsBounded (x : ForkedBeaconState preset) : Prop :=
  ∀ gloas : .glamsterdam ≤ x.fork,
    (x.state.pendingPartialWithdrawals (Nat.le_trans (by decide) gloas)).data.size ≤
      preset.PENDING_PARTIAL_WITHDRAWALS_LIMIT.toNat

/-- An upgrade keeps the queue within the limit, across forks.

The upgrade to Gloas starts the queue from a Fulu state, whose type bounds it.

The upgrades to Heze and to PQ carry its entries. -/
private theorem ForkedPartialsBounded.upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (fits : ForkedPartialsBounded pre)
    (computed : Consensus.upgradeNext config checks pre = .ok post) :
    ForkedPartialsBounded post.val := by
  obtain ⟨source, state⟩ := pre
  cases source <;>
    simp only [Consensus.upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at computed
  -- The upgrades to a fork before Gloas give a state with no bound to meet.
  all_goals obtain ⟨_, upgraded, rfl⟩ := computed
  any_goals (intro gloas; exfalso; dsimp only at gloas; revert gloas; decide)
  -- The upgrade to Gloas copies the queue of a Fulu state.
  · intro _
    rw [upgradeToGloas_pendingPartialWithdrawals upgraded]
    exact (state.pendingPartialWithdrawals _).size_le (by decide)
  -- The upgrade to Heze carries the queue.
  · obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    exact fun _ => fits (Nat.le_refl _)
  -- The upgrade to PQ carries the queue.
  · obtain ⟨_, _, _, _, _, -, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp upgraded
    exact fun _ => fits (show Fork.glamsterdam ≤ Fork.hegota by decide)

/-- One step of a run keeps the queue within the limit, across forks. -/
private theorem ForkedPartialsBounded.step {x y : ForkedBeaconState preset}
    (fits : ForkedPartialsBounded x) (step : Step config checks x y) :
    ForkedPartialsBounded y := by
  cases step with
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    -- Each upgrade keeps the bound, and so does the slot before them.
    refine processUpgrades_induction (forked := ⟨x.fork, advanced⟩)
      (fun held stepOk => held.upgradeNext stepOk) (fun gloas => ?_) upgraded
    exact pendingPartialsKept_of_same
      (partialsSame_advanceSlot (Nat.le_trans (by decide) gloas) advancedOk) (fits gloas)
  | block _ _ _ computed =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps computed
    exact fun gloas => pendingPartialsKept_processBlock gloas run.processedOk (fits gloas)

/-- A run keeps the queue of pending partial withdrawals within its limit.

Before Gloas the type of the queue bounds it, so the condition is on a first state from Gloas. -/
theorem Run.pendingPartialWithdrawals_size_le {x y : ForkedBeaconState preset}
    -- From Gloas, the queue of the first state is within `PENDING_PARTIAL_WITHDRAWALS_LIMIT`.
    (fits : ∀ gloas : .glamsterdam ≤ x.fork,
      (x.state.pendingPartialWithdrawals (Nat.le_trans (by decide) gloas)).data.size ≤
        preset.PENDING_PARTIAL_WITHDRAWALS_LIMIT.toNat)
    -- The run reaches `y` from `x`.
    (run : Run config checks x y)
    -- The last state is at Electra or later.
    (electra : .pectra ≤ y.fork) :
    -- Its queue has at most `PENDING_PARTIAL_WITHDRAWALS_LIMIT` entries.
    (y.state.pendingPartialWithdrawals electra).data.size ≤
      preset.PENDING_PARTIAL_WITHDRAWALS_LIMIT.toNat := by
  have bounded : ForkedPartialsBounded y := by
    clear electra
    induction run with
    | nil => exact fits
    | snoc _ step held => exact held.step step
  by_cases gloas : .glamsterdam ≤ y.fork
  · exact bounded gloas
  · exact (y.state.pendingPartialWithdrawals electra).size_le (Nat.lt_of_not_le gloas)

end EthLib.Consensus
