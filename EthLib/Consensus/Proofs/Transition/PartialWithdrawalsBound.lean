module

public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.PayloadInputs
import EthLib.Consensus.Proofs.Transition.Slot
import EthLib.Consensus.Proofs.Transition.Upgrade
import EthLib.Consensus.Proofs.Transition.Withdrawals
import EthLib.Consensus.Transition.ForkBoundary

/-!
# Proofs: pending partial withdrawal queue capacity

From Gloas the pending partial withdrawal queue has no type-level limit.

On every run starting before Gloas, the admission check still keeps its size within the preset cap.

See [EIP-7002] and [EIP-7732].

[EIP-7002]: https://eips.ethereum.org/EIPS/eip-7002
[EIP-7732]: https://eips.ethereum.org/EIPS/eip-7732
-/

@[expose] public section

namespace EthLib.Consensus

open Base Base.Uint64

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {s t u : BeaconState preset fork} {electra : .pectra ≤ fork}

/-- A transition step keeps a bounded pending partial withdrawal queue within the preset limit. -/
private def PendingPartialsKept (electra : .pectra ≤ fork)
    (s t : BeaconState preset fork) : Prop :=
  (s.pendingPartialWithdrawals electra).data.size ≤ preset.PENDING_PARTIAL_WITHDRAWALS_LIMIT.toNat →
  (t.pendingPartialWithdrawals electra).data.size ≤ preset.PENDING_PARTIAL_WITHDRAWALS_LIMIT.toNat

/-- An unchanged state preserves the pending partial withdrawal queue bound. -/
private theorem pendingPartialsKept_refl (a : BeaconState preset fork) :
    PendingPartialsKept electra a a := id

/-- Composing two bound-preserving steps preserves the pending partial withdrawal queue bound. -/
private theorem pendingPartialsKept_trans (first : PendingPartialsKept electra s t)
    (second : PendingPartialsKept electra t u) : PendingPartialsKept electra s u :=
  fun fits => second (first fits)

/-- Initiating a validator exit leaves the pending partial withdrawal queue unchanged. -/
private theorem pendingPartialsKept_initiateValidatorExit {index : ValidatorIndex}
    (computed : initiateValidatorExit config s index = .ok t) :
    PendingPartialsKept electra s t := by
  unfold PendingPartialsKept
  rw [pendingPartialWithdrawals_initiateValidatorExit computed]
  exact id

/-- At capacity, a withdrawal request cannot append a pending partial withdrawal. -/
private theorem pendingPartialsKept_withdrawalRequest_atCap {request : WithdrawalRequest}
    (full : (s.pendingPartialWithdrawals electra).data.size =
      preset.PENDING_PARTIAL_WITHDRAWALS_LIMIT.toNat)
    (computed : processWithdrawalRequest config s electra request = .ok t) :
    PendingPartialsKept electra s t := by
  by_cases allOut : request.amount = FULL_EXIT_REQUEST_AMOUNT
  · unfold processWithdrawalRequest at computed
    cases found : findValidatorByPubkey s request.validatorPubkey with
    | none =>
      simp only [allOut, beq_self_eq_true, Bool.not_true, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, found, pure, Except.pure, Except.ok.injEq] at computed
      subst t
      exact pendingPartialsKept_refl _
    | some index =>
      simp only [allOut, beq_self_eq_true, Bool.not_true, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, found, bind_ok_iff, pure, Except.pure] at computed
      obtain ⟨_, _, computed⟩ := computed
      split at computed
      · obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
        split at computed
        · obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
          split at computed
          · exact pendingPartialsKept_initiateValidatorExit (liftAccessor_ok.mp computed)
          · cases computed
            exact pendingPartialsKept_refl _
        · cases computed
          exact pendingPartialsKept_refl _
      · cases computed
        exact pendingPartialsKept_refl _
  · simp [processWithdrawalRequest, full, allOut, pure, Except.pure] at computed
    subst t
    exact pendingPartialsKept_refl _

/-- Every withdrawal request preserves the pending partial withdrawal queue bound. -/
private theorem pendingPartialsKept_withdrawalRequest {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config s electra request = .ok t) :
    PendingPartialsKept electra s t := by
  intro fits
  rcases Nat.eq_or_lt_of_le fits with full | room
  · exact pendingPartialsKept_withdrawalRequest_atCap full computed fits
  rcases withdrawalRequest_cases computed with rfl | ⟨_, _, _, exitOk⟩ | ⟨_, _, _, _, part⟩
  · exact fits
  · exact pendingPartialsKept_initiateValidatorExit exitOk fits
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

/-- A consolidation request leaves the pending partial withdrawal queue unchanged. -/
private theorem pendingPartialsKept_consolidationRequest {request : ConsolidationRequest}
    (computed : processConsolidationRequest config s electra request = .ok t) :
    PendingPartialsKept electra s t := by
  rcases consolidationRequest_cases computed with rfl | ⟨_, _, _, change⟩ | ⟨_, _, _, _, _, queued⟩
  · exact pendingPartialsKept_refl _
  · simp only [switchToCompoundingValidator, bind_ok_iff] at change
    obtain ⟨_, _, _, written, excess⟩ := change
    obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes excess
    obtain ⟨_, rfl⟩ := setValidator_ok written
    exact id
  · obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
    obtain ⟨_, eq⟩ := setValidator_ok run.writtenOk
    rw [ConsolidationRun.result, eq]
    exact id

/-- Processing a parent execution payload preserves the pending partial withdrawal queue bound. -/
private theorem pendingPartialsKept_parentPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks s gloas body = .ok t) :
    PendingPartialsKept electra s t := by
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ |
    ⟨-, a, b, c, d, f, l, _, settled, deposits, withdrawals, consolidations, builders,
      leaving, -, rfl⟩
  · exact pendingPartialsKept_refl _
  have start : PendingPartialsKept electra s a := by
    rw [settleParentPayment_eq settled]
    exact id
  have one := foldlM_ok_rel (PendingPartialsKept electra) pendingPartialsKept_refl
    pendingPartialsKept_trans (fun _ _ _ call => by
      obtain ⟨_, rfl⟩ := processDepositRequest_ok call
      exact id) deposits
  have two := foldlM_ok_rel (PendingPartialsKept electra) pendingPartialsKept_refl
    pendingPartialsKept_trans (fun _ _ _ call => pendingPartialsKept_withdrawalRequest call)
    withdrawals
  have three := foldlM_ok_rel (PendingPartialsKept electra) pendingPartialsKept_refl
    pendingPartialsKept_trans (fun _ _ _ call => pendingPartialsKept_consolidationRequest call)
    consolidations
  have four := foldlM_ok_rel (PendingPartialsKept electra) pendingPartialsKept_refl
    pendingPartialsKept_trans (fun _ _ _ call => by
      obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders call
      exact id) builders
  have five := foldlM_ok_rel (PendingPartialsKept electra) pendingPartialsKept_refl
    pendingPartialsKept_trans (fun _ _ _ call => by
      obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders call
      exact id) leaving
  exact pendingPartialsKept_trans start
    (pendingPartialsKept_trans one
      (pendingPartialsKept_trans two
        (pendingPartialsKept_trans three
          (pendingPartialsKept_trans four five))))

/-- Applying expected withdrawals can only shrink the pending partial withdrawal queue. -/
private theorem pendingPartialsKept_applyExpectedWithdrawals {capella : .shapella ≤ fork}
    {expected : ExpectedWithdrawals}
    (computed : applyExpectedWithdrawals s capella expected = .ok t) :
    PendingPartialsKept electra s t := by
  refine applyExpectedWithdrawals_of_partialUpdate (PendingPartialsKept electra)
    (PendingPartialsKept electra) pendingPartialsKept_refl pendingPartialsKept_trans
    pendingPartialsKept_trans pendingPartialsKept_trans (fun call => ?_)
    (fun _ _ => id) (fun _ _ _ => id) (fun _ _ _ _ => id) (fun _ _ => id) (fun _ _ => id)
    ?_ (fun _ => pendingPartialsKept_refl) computed
  · rw [applyWithdrawal_eq call]
    exact id
  · intro _ _ fits
    simp only [updatePendingPartialWithdrawals, Array.size_extract]
    omega

/-- Slashing a validator preserves the pending partial withdrawal queue bound. -/
private theorem pendingPartialsKept_slashValidator {index : ValidatorIndex}
    {whistleblower : Option ValidatorIndex}
    (computed : slashValidator config s index whistleblower = .ok t) :
    PendingPartialsKept electra s t := by
  obtain ⟨r, rfl⟩ := slashValidator_ok computed
  have exited := pendingPartialsKept_initiateValidatorExit (electra := electra) r.exitedOk
  obtain ⟨_, markedEq⟩ := setValidator_ok r.markedOk
  obtain ⟨_, loweredEq⟩ := decreaseBalance_eq_ok_iff.mp r.loweredOk
  rw [r.result_writes]
  have marked : PendingPartialsKept electra s r.marked := by rw [markedEq]; exact exited
  have lowered : PendingPartialsKept electra s r.lowered := by rw [loweredEq]; exact marked
  have raised : PendingPartialsKept electra s r.raised := by
    rw [increaseBalance_frame r.raisedOk]
    exact lowered
  rw [increaseBalance_frame r.whistleblowerPaidOk]
  exact raised

/-- From Gloas, block operations preserve the pending partial withdrawal queue bound. -/
private theorem pendingPartialsKept_processOperations (gloas : .glamsterdam ≤ fork)
    {body : BeaconBlockBody preset fork} {slot : Slot}
    (computed : processOperations config checks s body slot = .ok t) :
    PendingPartialsKept electra s t := by
  obtain ⟨r, rfl⟩ := processOperations_steps_of_gloas gloas computed
  rw [r.result_eq_changed]
  have proposerSlashings := foldlM_ok_rel (PendingPartialsKept electra) pendingPartialsKept_refl
    pendingPartialsKept_trans (fun _ _ _ call =>
      pendingPartialsKept_slashValidator (slashValidator_of_processProposerSlashing call))
    r.proposerSlashedOk
  have attesterSlashings := foldlM_ok_rel (PendingPartialsKept electra) pendingPartialsKept_refl
    pendingPartialsKept_trans (fun _ _ _ call =>
      foldlM_slashIfSlashable_rel (PendingPartialsKept electra) pendingPartialsKept_refl
        pendingPartialsKept_trans (fun _ _ slashed => pendingPartialsKept_slashValidator slashed)
        (foldlM_slashIfSlashable_of_processAttesterSlashing call))
    r.attesterSlashedOk
  have attestations := foldlM_ok_rel (PendingPartialsKept electra) pendingPartialsKept_refl
    pendingPartialsKept_trans (fun x _ y call => by
      rw [processAttestation_of_altair (Nat.le_trans (by decide) gloas)] at call
      obtain ⟨_, _, _, u, raised, eq⟩ := processAttestationAltair_writes call
      have kept : PendingPartialsKept electra x u := by
        rw [increaseBalance_frame raised]
        unfold setEpochParticipation
        split <;> exact id
      rw [eq]
      exact kept) r.attestedOk
  have exits := foldlM_ok_rel (PendingPartialsKept electra) pendingPartialsKept_refl
    pendingPartialsKept_trans (fun _ _ _ call =>
      pendingPartialsKept_initiateValidatorExit (processVoluntaryExit_initiates call))
    r.exitedOk
  have changes := foldlM_ok_rel (PendingPartialsKept electra) pendingPartialsKept_refl
    pendingPartialsKept_trans (fun _ _ _ call => by
      obtain ⟨change, rfl⟩ := processBlsToExecutionChange_ok call
      obtain ⟨_, eq⟩ := setValidator_ok change.nextOk
      rw [BlsToExecutionChangeRun.result, eq]
      exact id) r.changedOk
  exact pendingPartialsKept_trans proposerSlashings
    (pendingPartialsKept_trans attesterSlashings
      (pendingPartialsKept_trans attestations (pendingPartialsKept_trans exits changes)))

/-- From Gloas, processing a block preserves the pending partial withdrawal queue bound. -/
private theorem pendingPartialsKept_processBlock (gloas : .glamsterdam ≤ fork)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine s block = .ok t) :
    PendingPartialsKept electra s t := by
  obtain ⟨p, h, w, _, r, v, o, _, payload, header, withdrawals, bid, reveal, vote, ops, sync⟩ :=
    processBlock_gloas_ok gloas computed
  have before : PendingPartialsKept electra s h := by
    obtain ⟨_, _, rfl⟩ := processBlockHeader_eq header
    exact pendingPartialsKept_parentPayload (t := p) payload
  have swept : PendingPartialsKept electra h w := by
    rcases (processWithdrawals_eq_ok_iff_of_le gloas).mp withdrawals with ⟨_, rfl⟩ | ⟨_, _, _, paid⟩
    · exact pendingPartialsKept_refl _
    · exact pendingPartialsKept_applyExpectedWithdrawals paid
  have revealed : PendingPartialsKept electra w r := by
    obtain ⟨_, rfl⟩ := processRandao_eq reveal
    obtain ⟨_, rfl⟩ := processExecutionPayloadBid_eq bid
    exact id
  have voted : PendingPartialsKept electra r v := by
    rw [← (processEth1Data_eq vote).2.2]
    exact id
  have synced : PendingPartialsKept electra o t := by
    obtain ⟨_, rfl⟩ := processSyncAggregate_eq sync
    exact id
  exact pendingPartialsKept_trans before
    (pendingPartialsKept_trans swept
      (pendingPartialsKept_trans revealed
        (pendingPartialsKept_trans voted
          (pendingPartialsKept_trans (pendingPartialsKept_processOperations gloas ops) synced))))

/-- Epoch-processing frame laws for the pending partial withdrawal queue bound. -/
private theorem epochFrameLaws_pendingPartialsKept (electra : .pectra ≤ fork) :
    EpochFrameLaws (@PendingPartialsKept preset fork electra) where
  refl := pendingPartialsKept_refl
  trans := pendingPartialsKept_trans
  setValidatorAt := fun ok _ _ _ _ _ => by obtain ⟨_, rfl⟩ := setValidatorAt_ok ok; exact id
  increaseBalance := fun ok => by rw [increaseBalance_frame ok]; exact id
  decreaseBalance := fun ok => by obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp ok; exact id
  initiateValidatorExit := fun ok => pendingPartialsKept_initiateValidatorExit ok
  addValidatorToRegistry := fun ok _ => by obtain ⟨_, rfl⟩ := addValidatorToRegistry_ok ok; exact id
  eth1DataVotes _ _ := id
  inactivityScores _ _ := id
  slashings _ _ := id
  randaoMixes _ _ := id
  historicalRoots _ _ := id
  historicalSummaries _ _ := id
  participationRecords _ := id
  pendingDeposits _ _ _ := id
  pendingConsolidations _ _ := id
  syncCommittees _ _ _ := id
  proposerLookahead _ _ := id
  ptcWindow _ _ := id

/-- Processing an epoch preserves the pending partial withdrawal queue bound. -/
private theorem pendingPartialsKept_processEpoch
    (computed : processEpoch config checks s = .ok t) : PendingPartialsKept electra s t := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) electra
  rw [processEpoch_of_altair altair] at computed
  obtain ⟨j, r, justified, head, tail⟩ :=
    (epochFrameLaws_pendingPartialsKept electra).processEpochAltair_rotationSplit
    (fun _ call => by rw [processBuilderPendingPayments_eq call]; exact id) computed
  have first : PendingPartialsKept electra s j := by
    rw [processJustificationAndFinalization_eq justified]
    exact id
  have last : PendingPartialsKept electra r t := fun fits => tail fits
  exact pendingPartialsKept_trans first (pendingPartialsKept_trans head last)

/-- Advancing one slot preserves the pending partial withdrawal queue bound. -/
private theorem pendingPartialsKept_advanceSlot
    (computed : advanceSlot config checks s = .ok t) : PendingPartialsKept electra s t := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cached⟩ := processSlot_ok run.cachedOk
  rcases processEpochIfLastSlot_cases run.epochedOk with ⟨_, call⟩ | ⟨_, unchanged⟩
  · have next := pendingPartialsKept_processEpoch (electra := electra) call
    rw [cached] at next
    exact next
  · rw [AdvanceSlotRun.result, unchanged, cached]
    exact id

/-- A forked state has its pending partial withdrawal queue within the preset cap when present. -/
private def ForkedPendingPartialsBounded (x : ForkedBeaconState preset) : Prop :=
  ∀ electra : .pectra ≤ x.fork,
    (x.state.pendingPartialWithdrawals electra).data.size ≤
      preset.PENDING_PARTIAL_WITHDRAWALS_LIMIT.toNat

/-- Before Gloas the type of the pending partial withdrawal queue bounds its size. -/
private theorem forkedPendingPartialsBounded_of_lt {x : ForkedBeaconState preset}
    (before : x.fork < .glamsterdam) : ForkedPendingPartialsBounded x :=
  fun electra => (x.state.pendingPartialWithdrawals electra).size_le before

/-- Upgrading across one fork boundary preserves the pending partial withdrawal queue bound. -/
private theorem forkedPendingPartialsBounded_upgradeNext {x : ForkedBeaconState preset}
    {y : {y : ForkedBeaconState preset // x.fork < y.fork}}
    (fits : ForkedPendingPartialsBounded x)
    (computed : upgradeNext config checks x = .ok y) : ForkedPendingPartialsBounded y.val := by
  obtain ⟨f, a⟩ := x
  cases f <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at computed
  · obtain ⟨_, _, rfl⟩ := computed
    exact forkedPendingPartialsBounded_of_lt (by dsimp only; decide)
  · subst computed; exact forkedPendingPartialsBounded_of_lt (by dsimp only; decide)
  · subst computed; exact forkedPendingPartialsBounded_of_lt (by dsimp only; decide)
  · subst computed; exact forkedPendingPartialsBounded_of_lt (by dsimp only; decide)
  · obtain ⟨_, _, rfl⟩ := computed
    exact forkedPendingPartialsBounded_of_lt (by dsimp only; decide)
  · obtain ⟨_, _, rfl⟩ := computed
    exact forkedPendingPartialsBounded_of_lt (by dsimp only; decide)
  · obtain ⟨_, call, rfl⟩ := computed
    intro electra
    dsimp only
    rw [upgradeToGloas_pendingPartialWithdrawals call]
    exact fits (by dsimp only; decide)

/-- Processing all scheduled fork upgrades preserves the pending partial withdrawal queue bound. -/
private theorem forkedPendingPartialsBounded_processUpgrades {x y : ForkedBeaconState preset}
    (fits : ForkedPendingPartialsBounded x)
    (computed : processUpgrades config checks x = .ok y) : ForkedPendingPartialsBounded y := by
  fun_induction processUpgrades config checks x generalizing y with
  | case1 a _ more =>
    obtain ⟨b, call, rest⟩ := bind_ok_iff.mp computed
    exact more b (forkedPendingPartialsBounded_upgradeNext fits call) rest
  | case2 a _ =>
    cases computed
    exact fits

/-- Advancing a slot across fork boundaries preserves the pending partial withdrawal queue bound. -/
private theorem forkedPendingPartialsBounded_advanceSlotAcross {x y : ForkedBeaconState preset}
    (fits : ForkedPendingPartialsBounded x)
    (computed : advanceSlotAcross config checks x = .ok y) : ForkedPendingPartialsBounded y := by
  obtain ⟨a, step, migration⟩ := bind_ok_iff.mp computed
  exact forkedPendingPartialsBounded_processUpgrades (x := ⟨x.fork, a⟩)
    (fun electra => pendingPartialsKept_advanceSlot step (fits electra)) migration

/-- Applying a signed block preserves the pending partial withdrawal queue bound. -/
private theorem forkedPendingPartialsBounded_applySignedBlock
    {engine : ExecutionEngine preset fork} {block : SignedBeaconBlock preset fork}
    {validate : Bool} (fits : ForkedPendingPartialsBounded ⟨fork, s⟩)
    (computed : applySignedBlock config checks engine s block validate = .ok t) :
    ForkedPendingPartialsBounded ⟨fork, t⟩ := by
  by_cases gloas : .glamsterdam ≤ fork
  · obtain ⟨run, rfl⟩ := applySignedBlock_steps computed
    exact fun electra => pendingPartialsKept_processBlock gloas run.processedOk (fits electra)
  · exact forkedPendingPartialsBounded_of_lt (Nat.lt_of_not_le gloas)

/-- On any run starting before Gloas, the pending partial withdrawal queue stays within the cap. -/
theorem Run.pendingPartialWithdrawals_size_le {x y : ForkedBeaconState preset}
    -- The run starts at a fork before Gloas.
    (before : x.fork < .glamsterdam)
    -- The run reaches `y` from `x`.
    (run : Run config checks x y)
    -- The final state `y` is at Electra or later.
    (electra : .pectra ≤ y.fork) :
    -- Its pending partial withdrawal queue has at most `PENDING_PARTIAL_WITHDRAWALS_LIMIT` entries.
    (y.state.pendingPartialWithdrawals electra).data.size ≤
      preset.PENDING_PARTIAL_WITHDRAWALS_LIMIT.toNat := by
  have bounded : ForkedPendingPartialsBounded y := by
    clear electra
    induction run with
    | nil => exact forkedPendingPartialsBounded_of_lt before
    | snoc _ step ih =>
      cases step with
      | slot ok => exact forkedPendingPartialsBounded_advanceSlotAcross ih ok
      | block _ _ _ ok => exact forkedPendingPartialsBounded_applySignedBlock ih ok
  exact bounded electra

end EthLib.Consensus
