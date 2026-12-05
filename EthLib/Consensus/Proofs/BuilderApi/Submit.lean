module

public import EthLib.Consensus.BuilderApi.Submit
public import EthLib.Consensus.Proofs.BuilderApi
public import EthLib.Consensus.Proofs.Transition.Execution
public import EthLib.Consensus.Proofs.Transition.Invariants

/-!
# Proofs: the answer of a builder to a signed blinded block

Each endpoint answers its success exactly when the block is valid for the builder.

It answers 400 exactly when the block is not.

A block whose proposer signature fails on the state of its slot gets 400.

So the separate check of the signature of a blinded block adds nothing to the transition.

The check of the slot against the payload timestamp, before the transition, changes no answer.
-/

@[expose] public section

namespace EthLib.Consensus.BuilderApi

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state : BeaconState preset fork}
  {range : HasBuilderApi fork} {payload : ExecutionPayload preset fork}
  {signed : SignedBlindedBeaconBlock preset fork}

/-- A signed blinded block that unblinds keeps its slot. -/
private theorem unblind_slot {range : HasBuilderApi fork} {payload : ExecutionPayload preset fork}
    {full : SignedBeaconBlock preset fork} (made : signed.unblind range payload = .ok full) :
    full.message.slot = signed.message.slot := by
  cases block : signed.message.unblind range payload with
  | error e => simp [SignedBlindedBeaconBlock.unblind, block, bind, Except.bind] at made
  | ok fullBlock =>
    simp only [SignedBlindedBeaconBlock.unblind, block, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at made
    subst made
    cases body : signed.message.body.unblind range payload with
    | error e => simp [BlindedBeaconBlock.unblind, body, bind, Except.bind] at block
    | ok fullBody =>
      simp only [BlindedBeaconBlock.unblind, body, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at block
      subst block
      rfl

/-- Advancing some count of slots keeps the time of genesis. -/
private theorem advanceSlots_genesisTime :
    ∀ {count : Nat} {state after : BeaconState preset fork},
      advanceSlots config checks count state = .ok after → after.genesisTime = state.genesisTime
  | 0, state, after, computed => by
    simp only [advanceSlots, pure, Except.pure, Except.ok.injEq] at computed
    rw [computed]
  | count + 1, state, after, computed => by
    simp only [advanceSlots, bind_ok_iff] at computed
    obtain ⟨next, nextOk, rest⟩ := computed
    rw [advanceSlots_genesisTime rest]
    obtain ⟨_, cached, epoched, -, cachedOk, epochedOk, rfl⟩ := advanceSlot_ok nextOk
    show epoched.genesisTime = state.genesisTime
    rw [← (frame_processSlot cachedOk).genesisTime]
    rcases epochIfLast_cases epochedOk with ⟨-, epoch⟩ | ⟨-, rfl⟩
    · obtain ⟨_, justifiedOk, frame⟩ := processEpoch_frame epoch
      exact frame.genesisTime.trans (processJustificationAndFinalization_keeps justifiedOk).1
    · rfl

/-- Advancing to a later slot keeps the time of genesis. -/
private theorem processSlots_genesisTime {slot : Slot} {after : BeaconState preset fork}
    (computed : processSlots config checks state slot = .ok after) :
    after.genesisTime = state.genesisTime := by
  simp only [processSlots, bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨_, _, advanced⟩ := computed
  exact advanceSlots_genesisTime advanced

/-- A payload that runs has the timestamp of the slot of the state. -/
private theorem processExecutionPayload_time {after : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} {bellatrix : .bellatrix ≤ fork ∧ fork < .glamsterdam}
    (computed : processExecutionPayload config engine state body bellatrix = .ok after) :
    computeTimeAtSlot config state.genesisTime state.slot =
      .ok (body.executionPayload bellatrix).timestamp := by
  unfold processExecutionPayload at computed
  simp only [bind_ok_iff, ensure_ok_iff, liftSsz_ok, liftAccessor_ok, liftArith,
    mapError_ok_iff] at computed
  obtain ⟨_, _, _, _, _, _, time, timeOk, _, same, _⟩ := computed
  rw [timeOk, same]

/-- A block that the transition accepts has a slot that gives the timestamp of its payload.

Before Capella an empty payload passes without the check of its time. -/
theorem payloadTimeMatches_of_stateTransition {full : SignedBeaconBlock preset fork}
    {post : BeaconState preset fork}
    (computed : stateTransition config checks engine state full = .ok post) :
    payloadTimeMatches config state range full.message = true := by
  unfold payloadTimeMatches
  dsimp only
  cases skip : (decide (fork < .shapella) && full.message.body.executionPayload range ==
      .empty preset fork) with
  | true => rfl
  | false =>
  rw [Bool.false_or]
  obtain ⟨transitionRun, -⟩ := stateTransition_steps computed
  have genesis := processSlots_genesisTime transitionRun.advancedOk
  have gloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt range.2
  -- The block runs its header, then its execution part, on the state at its slot.
  obtain ⟨headed, headedOk, executed, executedOk⟩ :
      ∃ headed, processBlockHeader transitionRun.advanced full.message = .ok headed ∧
        ∃ executed, processBlockExecution config checks engine headed full.message.body range.1 =
          .ok executed := by
    have started : ∃ start,
        stateBeforeOperations config checks engine transitionRun.advanced full.message =
          .ok start := by
      have blockOk := transitionRun.processedOk
      unfold processBlock at blockOk
      split at blockOk
      · simp only [processBlockAltair, bind_ok_iff] at blockOk
        obtain ⟨start, startOk, _⟩ := blockOk
        exact ⟨start, startOk⟩
      · simp only [bind_ok_iff] at blockOk
        obtain ⟨start, startOk, _⟩ := blockOk
        exact ⟨start, startOk⟩
    obtain ⟨_, startOk⟩ := started
    obtain ⟨run, -⟩ := stateBeforeOperations_ok startOk
    -- Before Gloas no parent payload runs, so the header runs on the state at the slot.
    have headedOk := run.headedOk
    rw [run.parentedBefore range.2] at headedOk
    exact ⟨run.headed, headedOk, run.executed, run.executedOk range.1⟩
  have headedFrame := (frame_processBlockHeader headedOk).toFrame
  -- The payload runs on a state with the slot and the time of genesis of the advanced state.
  obtain ⟨paid, paidFrame, paidOk⟩ : ∃ paid : BeaconState preset fork, Frame headed paid ∧
      ∃ after, processExecutionPayload config engine paid full.message.body range = .ok after := by
    obtain ⟨run, -⟩ := processBlockExecution_ok executedOk
    by_cases capella : .shapella ≤ fork
    · -- From Capella the payload runs on the state after the withdrawals.
      exact ⟨run.withdrawn, (frame_processWithdrawals (run.withdrawnOk capella)).toFrame, _,
        run.payloadOk range (.inl capella)⟩
    · -- Before Capella no withdrawals run, and the payload runs since execution is enabled.
      have before : fork < .shapella := Nat.lt_of_not_le capella
      have enabled : isExecutionEnabled headed full.message.body range = true := by
        simp only [before, decide_true, Bool.true_and] at skip
        simp [isExecutionEnabled, isMergeTransitionBlock, bne, skip]
      exact ⟨run.withdrawn, by rw [run.withdrawnBefore before]; exact Frame.refl _, _,
        run.payloadOk range (.inr enabled)⟩
  obtain ⟨_, paidOk⟩ := paidOk
  have time := processExecutionPayload_time paidOk
  rw [paidFrame.genesisTime, headedFrame.genesisTime, genesis, paidFrame.slot, headedFrame.slot,
    transitionRun.advanced_slot] at time
  simp [time]

/-- An endpoint answers its success exactly when the block is valid for the builder. -/
theorem submitBlindedBlockStatus_eq_success_iff {version : SubmitVersion} :
    submitBlindedBlockStatus config checks engine state range payload signed version =
        version.success ↔
      ValidBlindedBlock config checks engine state range payload signed := by
  unfold submitBlindedBlockStatus ValidBlindedBlock
  cases made : signed.unblind range payload with
  | error e => cases version <;> simp [SubmitVersion.success]
  | ok full =>
    cases run : stateTransition config checks engine state full with
    | error e =>
      cases payloadTimeMatches config state range full.message <;>
        cases version <;> simp [SubmitVersion.success, run]
    | ok post =>
      have timeOk := payloadTimeMatches_of_stateTransition (range := range) run
      cases version <;> simp [SubmitVersion.success, run, timeOk]

/-- An endpoint answers 400 exactly when the block is not valid for the builder. -/
theorem submitBlindedBlockStatus_eq_400_iff {version : SubmitVersion} :
    submitBlindedBlockStatus config checks engine state range payload signed version = 400 ↔
      ¬ ValidBlindedBlock config checks engine state range payload signed := by
  unfold submitBlindedBlockStatus ValidBlindedBlock
  cases made : signed.unblind range payload with
  | error e => simp
  | ok full =>
    cases run : stateTransition config checks engine state full with
    | error e => cases payloadTimeMatches config state range full.message <;> simp [run]
    | ok post =>
      have timeOk := payloadTimeMatches_of_stateTransition (range := range) run
      cases version <;> simp [SubmitVersion.success, run, timeOk]

/-- A block whose proposer signature fails gets 400, at both endpoints.

The signature is checked on the state at the slot of the block, whose proposer the block names.

The logs bloom of the preset is not empty, as in every preset of the source. -/
theorem submitBlindedBlockStatus_of_signature [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    {version : SubmitVersion}
    {pre : BeaconState preset fork}
    (slots : processSlots config checks state signed.message.slot = .ok pre)
    (proposer : getBeaconProposerIndex pre = .ok signed.message.proposerIndex)
    (bad : verifyBlindedBlockSignature config checks pre signed = .ok false) :
    submitBlindedBlockStatus config checks engine state range payload signed version = 400 := by
  unfold submitBlindedBlockStatus
  cases made : signed.unblind range payload with
  | error e => simp
  | ok full =>
    have sig := verifyBlockSignature_unblind (config := config) (checks := checks) made proposer
    have slot := unblind_slot made
    cases run : stateTransition config checks engine state full with
    | error e => cases payloadTimeMatches config state range full.message <;> simp [run]
    | ok post =>
      exfalso
      have fail : stateTransition config checks engine state full = .error
          (.invalidBlockSignature full.message.proposerIndex full.message.slot) := by
        simp only [stateTransition, applySignedBlock, checkBlockSignature, slot, slots, sig, bad,
          bind, Except.bind, pure, Except.pure, ensure]
        simp
      rw [fail] at run
      cases run

end EthLib.Consensus.BuilderApi
