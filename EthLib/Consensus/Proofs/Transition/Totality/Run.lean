module

public import EthLib.Consensus.Proofs.Transition.Totality.ChainHolds

/-!
# Proofs: every slot advance within the horizon succeeds on a bounded state

A run of slots advances a state one slot at a time, with the upgrades due on the way.

Each state that it reaches keeps the invariant, the shape of the state and the bounds of the run.

So every slot advance within the horizon succeeds, under five hypotheses on the states reached.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The facts that each state of a bounded run of slots keeps.

The run starts at a given epoch, and the bounds count the epochs since then.

Before Altair, the pending attestations are as block processing stored and checked them. -/
structure RunHolds (config : Config) (start : RunStart) (budget startEpoch : Nat) {fork : Fork}
    (state : BeaconState preset fork) : Prop where
  /-- The state is at the first epoch of the run or later. -/
  started : startEpoch ≤ (getCurrentEpoch state).toNat
  /-- The state keeps the invariant of the state transition. -/
  invariant : Invariant state
  /-- The state keeps its shape. -/
  shaped : Shaped state
  /-- Each pending attestation has its slot in its epoch, a nonzero delay, and a known proposer. -/
  wellFormed : PendingWellFormed state
  /-- The committee and the signers of each pending attestation succeed. -/
  resolved : PendingResolved config state
  /-- In the first two epochs after genesis, the two justified checkpoints are equal. -/
  early : JustifiedEarly state
  /-- Each pending attestation has the target and the source that its block checked. -/
  voted : PendingVoted config Set.univ state
  /-- The bounds of the run hold, after as many epochs as the state is past the first one. -/
  bounded : RunBounded config start budget ((getCurrentEpoch state).toNat - startEpoch) state
  /-- From the second epoch of the run, no one has signed in the current epoch. -/
  quietCurrent : startEpoch < (getCurrentEpoch state).toNat → QuietCurrent state
  /-- From the third epoch of the run, no one has signed. -/
  quiet : startEpoch + 2 ≤ (getCurrentEpoch state).toNat → Quiet state
  /-- Each slashed validator has an assigned exit. -/
  exiting : SlashedExitAssigned state
  /-- The pending consolidations are ordered, and each names two different validators. -/
  queued : PendingConsolidationsSound config state
  /-- Each validator with a participation flag set is active at the epoch of the flag. -/
  flagged : FlagsActive state

/-- A state that keeps the facts of a run keeps those of a chain whose blocks raise no bound. -/
theorem RunHolds.toChainHolds {start : RunStart} {budget startEpoch : Nat} {fork : Fork}
    {state : BeaconState preset fork} (holds : RunHolds config start budget startEpoch state)
    -- The effective balances are within the budget.
    (budgeted : effectiveBalanceSum state ≤ budget) :
    ChainHolds config start BlockStep.zero budget startEpoch 0 state := by
  refine ⟨holds.started, holds.invariant, holds.shaped, holds.wellFormed, holds.resolved,
    holds.early, holds.voted, Nat.zero_le _, ?_, ⟨0, 0, ?_⟩, holds.exiting, holds.queued,
    holds.flagged⟩
  · rw [RunStart.afterChain_zero]
    exact holds.bounded
  · -- Before any block, the chain has charged nothing.
    exact ChainCharge.zero holds.bounded.supply holds.bounded.slashed
      holds.invariant.balancesMatch budgeted

/-- A state of a bounded run, before the end of the run, has its effective balances in the budget.
-/
private theorem RunHolds.budgeted {start : RunStart} {budget epochs lastEpoch startEpoch : Nat}
    {fork : Fork} {state : BeaconState preset fork}
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (holds : RunHolds config start budget startEpoch state)
    (within : (state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs) :
    effectiveBalanceSum state ≤ budget := by
  have epoch := getCurrentEpoch_toNat state
  have next := Nat.div_le_div_right (c := preset.SLOTS_PER_EPOCH.toNat)
    (Nat.le_add_right state.slot.toNat 1)
  exact holds.bounded.effective_le conditions (by omega)

/-! ## One slot -/

/-- A state of a chain whose blocks raise no bound, with the absence of signers, is in a run. -/
private theorem RunHolds.of_chainHolds {start : RunStart} {budget startEpoch blocks : Nat}
    {fork : Fork}
    {state : BeaconState preset fork}
    (holds : ChainHolds config start BlockStep.zero budget startEpoch blocks state)
    (quietCurrent : startEpoch < (getCurrentEpoch state).toNat → QuietCurrent state)
    (quiet : startEpoch + 2 ≤ (getCurrentEpoch state).toNat → Quiet state) :
    RunHolds config start budget startEpoch state := by
  have bounded := holds.bounded
  rw [RunStart.afterChain_zero] at bounded
  exact ⟨holds.started, holds.invariant, holds.shaped, holds.wellFormed, holds.resolved,
    holds.early, holds.voted, bounded, quietCurrent, quiet, holds.exiting, holds.queued,
    holds.flagged⟩

/-- At the end of each epoch of a run, the signers hold at most the active balance.

In the first two epochs of the run this is the hypothesis, and after them no one has signed. -/
private theorem RunHolds.signers {start : RunStart} {budget startEpoch : Nat} {fork : Fork}
    {state : BeaconState preset fork} (holds : RunHolds config start budget startEpoch state)
    (signers : (getCurrentEpoch state).toNat < startEpoch + 2 →
      (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot state = .ok cached → SignersWithinActive config cached) :
    (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot state = .ok cached → SignersWithinActive config cached := by
  intro boundary cached cachedOk
  by_cases early : (getCurrentEpoch state).toNat < startEpoch + 2
  · exact signers early boundary cached cachedOk
  · obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
    exact (holds.quiet (by omega)).signers

/-- One slot keeps the absence of signers of a run, with the upgrades on the way. -/
private theorem RunHolds.quiet_of_advanceSlotAcross {start : RunStart} {budget startEpoch : Nat}
    {forked next : ForkedBeaconState preset}
    (holds : RunHolds config start budget startEpoch forked.state)
    (computed : advanceSlotAcross config checks forked = .ok next) :
    (startEpoch < (getCurrentEpoch next.state).toNat → QuietCurrent next.state) ∧
      (startEpoch + 2 ≤ (getCurrentEpoch next.state).toNat → Quiet next.state) := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
  have epochEq : getCurrentEpoch next.state = getCurrentEpoch advanced := by
    unfold getCurrentEpoch
    rw [processUpgrades_slot upgraded]
  rw [epochEq]
  -- The epoch moves on by at most one.
  have moves : (getCurrentEpoch advanced).toNat = (getCurrentEpoch forked.state).toNat ∨
      (getCurrentEpoch advanced).toNat = (getCurrentEpoch forked.state).toNat + 1 := by
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, advanceSlot_slot advancedOk,
      Nat.succ_div]
    split <;> simp
  refine ⟨fun late => ?_, fun late => ?_⟩
  · refine QuietCurrent.of_processUpgrades (forked := ⟨forked.fork, advanced⟩) ?_ upgraded
    change QuietCurrent advanced
    rcases moves with same | crossed
    · exact (holds.quietCurrent (by omega)).of_advanceSlot advancedOk
    · exact advanceSlot_quietCurrent_of_lt advancedOk (by omega)
  · refine Quiet.of_processUpgrades (forked := ⟨forked.fork, advanced⟩) ?_ upgraded
    change Quiet advanced
    rcases moves with same | crossed
    · exact (holds.quiet (by omega)).of_advanceSlot advancedOk
    · exact (holds.quietCurrent (by omega)).quiet_of_advanceSlot_of_lt advancedOk (by omega)

/-- One slot of a bounded run succeeds, with the upgrades due at the slot it reaches. -/
theorem RunHolds.advanceSlotAcross_exists_ok
    -- The states have lawful SSZ types, and three buffers of the preset have a positive length.
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    -- The bounds at the start, a budget, a count of epochs, and two epochs.
    {start : RunStart} {budget epochs lastEpoch startEpoch : Nat}
    -- The state before the slot, with its fork.
    {forked : ForkedBeaconState preset}
    -- The conditions of the run hold for that many epochs, up to the last epoch.
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    -- The run ends by the last epoch of the conditions.
    (fits : startEpoch + epochs ≤ lastEpoch)
    -- The state keeps the facts of a run that starts at `startEpoch`.
    (holds : RunHolds config start budget startEpoch forked.state)
    -- From Gloas, the state is sized, so that the slot can take its root.
    (sized : .glamsterdam ≤ forked.fork → Serialization.Ssz.SszType.Sized forked.state)
    -- The epoch of the next slot is at most the first epoch of the run plus the number of epochs.
    (within : (forked.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    -- In the first two epochs of the run, the signers hold at most the active balance.
    (signers : (getCurrentEpoch forked.state).toNat < startEpoch + 2 →
      (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot forked.state = .ok cached → SignersWithinActive config cached)
    -- At the end of an epoch, the draws of the epoch transition end.
    (draws : (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot forked.state = .ok cached → EpochDrawsEnd config checks cached)
    -- The draws of the upgrades due at the next slot end.
    (upgradeDraws : ∀ advanced, advanceSlot config checks forked.state = .ok advanced →
      ∀ upgrading, UpgradesPass config checks ⟨forked.fork, advanced⟩ upgrading →
        upgradeDue config upgrading = true → UpgradeDrawsEnd config upgrading)
    -- At Heze, a state that the upgrades pass has each valued pending payment name a builder.
    (paid : ∀ advanced, advanceSlot config checks forked.state = .ok advanced →
      ∀ upgrading, UpgradesPass config checks ⟨forked.fork, advanced⟩ upgrading →
        upgradeDue config upgrading = true → ForkedPaymentsInside upgrading)
    -- Before Altair, the epoch is within the limit before Altair.
    (limit : forked.fork < .altair →
      (getCurrentEpoch forked.state).toNat ≤ preset.epochLimitBeforeAltair) :
    -- The slot and its upgrades succeed.
    ∃ next, advanceSlotAcross config checks forked = .ok next := by
  exact ChainHolds.advanceSlotAcross_exists_ok conditions.toChain fits
    (holds.toChainHolds (holds.budgeted conditions within)) sized within
    (holds.signers signers) draws upgradeDraws paid limit

/-- One slot of a bounded run keeps the facts of the run, with the upgrades on the way. -/
theorem RunHolds.of_advanceSlotAcross
    -- The bounds at the start, a budget, a count of epochs, two epochs, and two states.
    {start : RunStart}
    {budget epochs lastEpoch startEpoch : Nat} {forked next : ForkedBeaconState preset}
    -- The conditions of the run hold for that many epochs, up to the last epoch.
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    -- The run ends by the last epoch of the conditions.
    (fits : startEpoch + epochs ≤ lastEpoch)
    -- The state keeps the facts of a run that starts at `startEpoch`.
    (holds : RunHolds config start budget startEpoch forked.state)
    -- The epoch of the next slot is at most the first epoch of the run plus the number of epochs.
    (within : (forked.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    -- In the first two epochs of the run, the signers hold at most the active balance.
    (signers : (getCurrentEpoch forked.state).toNat < startEpoch + 2 →
      (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot forked.state = .ok cached → SignersWithinActive config cached)
    (backlog : .pq ≤ next.fork → ConsolidationBacklogBounded config forked.state)
    -- The slot and its upgrades take `forked` to `next`.
    (computed : advanceSlotAcross config checks forked = .ok next) :
    -- The next state keeps the facts of the run.
    RunHolds config start budget startEpoch next.state := by
  obtain ⟨quietCurrent, quiet⟩ := holds.quiet_of_advanceSlotAcross computed
  exact RunHolds.of_chainHolds
    (ChainHolds.of_advanceSlotAcross conditions.toChain fits
    (holds.toChainHolds (holds.budgeted conditions within)) within (holds.signers signers) backlog
      computed)
    quietCurrent quiet

/-- A run of slots succeeds and keeps a fact when each of its slot advances does. -/
theorem advanceSlotsAcross_of_step
    -- The fact that the run keeps, and a condition on each state before a slot.
    {Holds Ahead : ForkedBeaconState preset → Prop}
    -- The last epoch of the run.
    {lastEpoch : Nat}
    -- A slot advance from a state with the fact succeeds and keeps it, under three conditions.
    (step : ∀ {forked : ForkedBeaconState preset}, Holds forked →
      -- Its next slot is within the last epoch.
      (forked.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat ≤ lastEpoch →
      -- Its state meets the condition.
      Ahead forked →
      -- Before Altair, its epoch is within the epoch limit before Altair.
      (forked.fork < .altair →
        (getCurrentEpoch forked.state).toNat ≤ preset.epochLimitBeforeAltair) →
      ∃ next, advanceSlotAcross config checks forked = .ok next ∧ Holds next) :
    -- For a count of slots, the run starts from a state with the fact.
    ∀ (count : Nat) {forked : ForkedBeaconState preset}, Holds forked →
      -- Its last slot is within the last epoch.
      (forked.state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat ≤ lastEpoch →
      -- It meets the condition at each state it reaches before its end.
      (∀ steps < count, ∀ reached,
        advanceSlotsAcross config checks steps forked = .ok reached → Ahead reached) →
      -- Before Altair, it ends within the epoch limit.
      EpochLimitBeforeAltair forked count →
      -- The run succeeds, and its last state has the fact.
      ∃ after, advanceSlotsAcross config checks count forked = .ok after ∧ Holds after := by
  intro count
  induction count with
  | zero => exact fun holds _ _ _ => ⟨_, rfl, holds⟩
  | succ count ih =>
    intro forked holds within ahead limit
    have stepWithin : (forked.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat ≤ lastEpoch :=
      (Nat.div_le_div_right (by omega)).trans within
    have stepLimit : forked.fork < .altair →
        (getCurrentEpoch forked.state).toNat ≤ preset.epochLimitBeforeAltair := fun before => by
      rw [getCurrentEpoch_toNat]
      exact (Nat.div_le_div_right (by omega)).trans (limit before)
    obtain ⟨next, nextOk, nextHolds⟩ :=
      step holds stepWithin (ahead 0 (Nat.succ_pos _) forked rfl) stepLimit
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp nextOk
    have nextSlot : next.state.slot.toNat = forked.state.slot.toNat + 1 := by
      rw [processUpgrades_slot upgraded]
      exact advanceSlot_slot advancedOk
    have nextConsensusFork : forked.fork ≤ next.fork :=
      processUpgrades_fork_le (forked := ⟨forked.fork, advanced⟩) upgraded
    -- The rest of the run starts from the next state, one step later.
    have shifted : ∀ {steps reached}, advanceSlotsAcross config checks steps next = .ok reached →
        advanceSlotsAcross config checks (steps + 1) forked = .ok reached := fun reachedOk => by
      simp only [advanceSlotsAcross, nextOk, bind, Except.bind]
      exact reachedOk
    obtain ⟨after, afterOk, afterHolds⟩ := ih (forked := next) nextHolds
      (by rwa [nextSlot, Nat.add_right_comm, Nat.add_assoc])
      (fun steps below reached reachedOk =>
        ahead (steps + 1) (by omega) reached (shifted reachedOk))
      (fun before => by
        rw [nextSlot, Nat.add_right_comm, Nat.add_assoc]
        exact limit (Nat.lt_of_le_of_lt nextConsensusFork before))
    exact ⟨after, by simp only [advanceSlotsAcross, nextOk, bind, Except.bind]; exact afterOk,
      afterHolds⟩

/-- A run of slots from a state of a run succeeds and keeps the facts of the run. -/
private theorem advanceSlotsAcross_run
    -- The states have lawful SSZ types, and three buffers of the preset have a positive length.
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    -- The bounds at the start, a budget, a count of epochs, and two epochs.
    {start : RunStart} {budget epochs lastEpoch startEpoch : Nat}
    -- The conditions of the run hold for that many epochs, up to the last epoch.
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    -- The run ends by the last epoch of the conditions.
    (fits : startEpoch + epochs ≤ lastEpoch) :
    -- For a count of slots, the state keeps the facts of a run that starts at `startEpoch`.
    ∀ (count : Nat) {forked : ForkedBeaconState preset},
      RunHolds config start budget startEpoch forked.state →
      -- The last slot is in an epoch at most `startEpoch + epochs`.
      (forked.state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs →
      -- In the first two epochs of the run, the signers hold at most the active balance.
      (∀ steps < count, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
        (getCurrentEpoch reached.state).toNat < startEpoch + 2 →
        (reached.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
        ∀ cached, processSlot reached.state = .ok cached → SignersWithinActive config cached) →
      -- The draws end, and the states it reaches are sized.
      DrawsEnd config checks forked count → UpgradesPaid config checks forked count →
      SlotBacklogsBounded config checks forked count →
      -- Before Altair, the run ends within the epoch limit.
      StatesSized config checks forked count → EpochLimitBeforeAltair forked count →
      -- The run succeeds, and its last state keeps the facts of the run.
      ∃ after, advanceSlotsAcross config checks count forked = .ok after ∧
        RunHolds config start budget startEpoch after.state :=
  fun count _ holds within signers draws paid backlogs sized limit =>
  advanceSlotsAcross_of_step
    (Holds := fun f => RunHolds config start budget startEpoch f.state)
    (Ahead := fun f =>
      ((getCurrentEpoch f.state).toNat < startEpoch + 2 →
        (f.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
        ∀ cached, processSlot f.state = .ok cached → SignersWithinActive config cached) ∧
      ((f.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
        ∀ cached, processSlot f.state = .ok cached → EpochDrawsEnd config checks cached) ∧
      (∀ advanced, advanceSlot config checks f.state = .ok advanced →
        ∀ upgrading, UpgradesPass config checks ⟨f.fork, advanced⟩ upgrading →
          upgradeDue config upgrading = true → UpgradeDrawsEnd config upgrading) ∧
      (∀ advanced, advanceSlot config checks f.state = .ok advanced →
        ∀ upgrading, UpgradesPass config checks ⟨f.fork, advanced⟩ upgrading →
          upgradeDue config upgrading = true → ForkedPaymentsInside upgrading) ∧
      (∀ next, advanceSlotAcross config checks f = .ok next → .pq ≤ next.fork →
        ConsolidationBacklogBounded config f.state) ∧
      (.glamsterdam ≤ f.fork → Serialization.Ssz.SszType.Sized f.state))
    (fun {forked} holds stepWithin ahead stepLimit => by
      obtain ⟨stepSigners, stepDraws, stepUpgradeDraws, stepPaid, stepBacklog, stepSized⟩ := ahead
      obtain ⟨next, nextOk⟩ := RunHolds.advanceSlotAcross_exists_ok conditions fits holds
        stepSized stepWithin stepSigners stepDraws stepUpgradeDraws stepPaid stepLimit
      exact ⟨next, nextOk, RunHolds.of_advanceSlotAcross conditions fits holds stepWithin
        stepSigners (stepBacklog next nextOk) nextOk⟩)
    count holds within (fun steps below reached reachedOk =>
      ⟨signers steps below reached reachedOk, (draws steps below reached reachedOk).1,
        (draws steps below reached reachedOk).2, paid steps below reached reachedOk,
        backlogs steps below reached reachedOk, sized steps below reached reachedOk⟩) limit

/-! ## The run -/

/-- A run of slots from a bounded state succeeds and keeps the facts of the run. -/
theorem advanceSlotsAcross_exists_ok_of_run
    -- The states have lawful SSZ types, and three buffers of the preset have a positive length.
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    -- The bounds at the start, a budget, a count of epochs, an epoch and a count of slots.
    {start : RunStart} {budget epochs lastEpoch count : Nat}
    -- The state the run starts from.
    {forked : ForkedBeaconState preset}
    -- The conditions of the run hold for that many epochs, up to the last epoch.
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    -- The last epoch is at least that many epochs past the epoch of the state.
    (fits : (getCurrentEpoch forked.state).toNat + epochs ≤ lastEpoch)
    -- The state keeps the facts of a run that starts at its own epoch.
    (holds : RunHolds config start budget (getCurrentEpoch forked.state).toNat forked.state)
    -- The last slot of the run is at most that many epochs past the epoch of the state.
    (within : (forked.state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat ≤
      (getCurrentEpoch forked.state).toNat + epochs)
    -- In its first two epochs, the signers hold at most the active balance.
    (signers : SignersEarly config checks forked count)
    -- The draws of the run end, at each state they read.
    (draws : DrawsEnd config checks forked count) (paid : UpgradesPaid config checks forked count)
    (backlogs : SlotBacklogsBounded config checks forked count)
    -- Each state from Gloas that the run reaches before its end is sized.
    (sized : StatesSized config checks forked count)
    -- Before Altair, the run ends within the epoch limit.
    (limit : EpochLimitBeforeAltair forked count) :
    -- The run succeeds, and its last state keeps the facts of the run.
    ∃ after, advanceSlotsAcross config checks count forked = .ok after ∧
      RunHolds config start budget (getCurrentEpoch forked.state).toNat after.state :=
  advanceSlotsAcross_run conditions fits count holds within signers draws paid backlogs sized limit

/-- Every slot advance within the horizon succeeds from a bounded state.

The run takes six hypotheses on the states it reaches.

The state that the advance returns keeps the facts of the run. -/
theorem processSlotsAcross_exists_ok_of_run
    -- The states have lawful SSZ types, and three buffers of the preset have a positive length.
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    -- The bounds at the start, a budget, a count of epochs and an epoch.
    {start : RunStart} {budget epochs lastEpoch : Nat}
    -- The state the advance starts from, and the target slot.
    {forked : ForkedBeaconState preset} {slot : Slot}
    -- The conditions hold for some number of epochs, which is within the horizon of the scores.
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    -- Their last epoch is at least that number of epochs past the epoch of the state.
    (fits : (getCurrentEpoch forked.state).toNat + epochs ≤ lastEpoch)
    -- The state keeps the facts of a run that starts at its own epoch.
    (holds : RunHolds config start budget (getCurrentEpoch forked.state).toNat forked.state)
    -- The target slot is after the slot of the state.
    (later : forked.state.slot < slot)
    -- The later slot is in an epoch at most that number of epochs past the epoch of the state.
    (within : slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤
      (getCurrentEpoch forked.state).toNat + epochs)
    -- In its first two epochs, the signers hold at most the active balance.
    (signers : SignersEarly config checks forked (slot.toNat - forked.state.slot.toNat))
    -- The draws end.
    (draws : DrawsEnd config checks forked (slot.toNat - forked.state.slot.toNat))
    -- At Heze, the states that its upgrades pass have their payments named.
    (paid : UpgradesPaid config checks forked (slot.toNat - forked.state.slot.toNat))
    -- At a slot that reaches PQ, the consolidation backlog fits.
    (backlogs : SlotBacklogsBounded config checks forked (slot.toNat - forked.state.slot.toNat))
    -- The states it reaches are sized.
    (sized : StatesSized config checks forked (slot.toNat - forked.state.slot.toNat))
    -- Before Altair, the run ends within the epoch limit.
    (limit : EpochLimitBeforeAltair forked (slot.toNat - forked.state.slot.toNat)) :
    -- The advance succeeds, and the state it returns keeps the facts of the run.
    ∃ after, processSlotsAcross config checks forked slot = .ok after ∧
      RunHolds config start budget (getCurrentEpoch forked.state).toNat after.state := by
  have ahead := UInt64.lt_iff_toNat_lt.mp later
  obtain ⟨after, afterOk, afterHolds⟩ := advanceSlotsAcross_exists_ok_of_run conditions fits
    holds (by rwa [Nat.add_sub_cancel' ahead.le]) signers draws paid backlogs sized limit
  exact ⟨after, processSlotsAcross_ok_iff.mpr ⟨later, afterOk⟩, afterHolds⟩

/-- On mainnet, every slot advance within `2.25 * 10^6` epochs succeeds from a bounded state. -/
theorem processSlotsAcross_exists_ok_mainnet
    -- The state the advance starts from.
    {forked : ForkedBeaconState Preset.mainnet}
    -- The epoch of the state is at most `2^40`, and a target slot.
    {slot : Slot} (early : (getCurrentEpoch forked.state).toNat ≤ 2 ^ 40)
    -- The state keeps the facts of a run from its epoch, mainnet bounds, budget 2^57 Gwei.
    (holds : RunHolds Config.mainnet (RunStart.mainnet (getCurrentEpoch forked.state).toNat)
      (2 ^ 57) (getCurrentEpoch forked.state).toNat forked.state)
    -- The target slot is after the slot of the state.
    (later : forked.state.slot < slot)
    -- The target slot is at most `2.25 * 10^6` epochs, about 27 years, past the state.
    (within : slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤
      (getCurrentEpoch forked.state).toNat + 2250000)
    -- In the first two epochs, the signers hold at most the active balance.
    (signers : SignersEarly Config.mainnet checks forked (slot.toNat - forked.state.slot.toNat))
    -- Each draw ends; unlike the draws at the cap, this survives the empty-slot leak from Electra.
    (draws : DrawsEnd Config.mainnet checks forked (slot.toNat - forked.state.slot.toNat))
    -- The states the advance reaches are sized.
    (sized : StatesSized Config.mainnet checks forked (slot.toNat - forked.state.slot.toNat))
    -- Before Altair, the advance ends within the epoch limit.
    (limit : EpochLimitBeforeAltair forked (slot.toNat - forked.state.slot.toNat)) :
    -- The advance succeeds, and the state it returns keeps the facts of the run.
    ∃ after, processSlotsAcross Config.mainnet checks forked slot = .ok after ∧
      RunHolds Config.mainnet (RunStart.mainnet (getCurrentEpoch forked.state).toNat) (2 ^ 57)
        (getCurrentEpoch forked.state).toNat after.state :=
  -- The bounds alone hold for that many epochs.
  processSlotsAcross_exists_ok_of_run (runConditions_mainnet early) (Nat.le_refl _) holds later
    within signers draws (UpgradesPaid.of_lt_pq (by
      have far : Config.mainnet.PQ_FORK_EPOCH.toNat = 2 ^ 64 - 1 := by decide
      have ahead := UInt64.lt_iff_toNat_lt.mp later
      rw [Nat.add_sub_cancel' ahead.le]
      omega)) .mainnet sized limit

/-! ## A start that meets the facts -/

/-- The empty state at genesis, before any deposit, keeps the facts of a run from its epoch.

It meets any bounds at the start and any budget, since it has no validator and no balance. -/
theorem runHolds_emptyGenesisState {fork : Fork} (before : fork < .altair) (start : RunStart)
    (budget : Nat) (genesisTime : UInt64) (eth1BlockHash : Hash32) (depositCount : UInt64)
    (bodyRoot : Root) :
    RunHolds config start budget 0 (emptyGenesisState (preset := preset) config before
      genesisTime eth1BlockHash depositCount bodyRoot) := by
  have never : ∀ {later : Fork}, .altair ≤ later → ¬ later ≤ fork := fun altair atLeast =>
    absurd (Nat.lt_of_lt_of_le before (Nat.le_trans altair atLeast)) (by simp)
  have quiet := emptyGenesisState_quiet (preset := preset) (config := config) before genesisTime
    eth1BlockHash depositCount bodyRoot
  have notAltair : ¬ .altair ≤ fork := fun altair => never altair (Nat.le_refl _)
  have notElectra : ¬ .pectra ≤ fork := never (by decide)
  refine
    { started := Nat.zero_le _
      invariant := emptyGenesisState_invariant before _ _ _ _
      shaped := ?_
      wellFormed := ?_
      resolved := ?_
      early := fun _ => rfl
      voted := ?_
      bounded := ?_
      quietCurrent := fun _ => quiet.1
      quiet := fun _ => quiet
      -- The registry is empty, so no validator is slashed.
      exiting := fun _ _ found => by simp [emptyGenesisState] at found
      queued := ⟨⟨fun electra => (notElectra electra).elim,
        fun electra => (notElectra electra).elim⟩, fun electra => (notElectra electra).elim⟩
      -- Before Altair a state has no flags.
      flagged := fun altair => (notAltair altair).elim }
  · exact ⟨rfl, fun altair => (notAltair altair).elim, fun altair => (notAltair altair).elim,
      fun _ member => by simp [emptyGenesisState] at member,
      fun electra => (notElectra electra).elim⟩
  · exact fun _ => ⟨fun _ member => by simp [emptyGenesisState] at member,
      fun _ member => by simp [emptyGenesisState] at member⟩
  · intro _ _ member
    simp [emptyGenesisState] at member
  · intro _ current _ member
    cases current <;> simp [recentPending, emptyGenesisState] at member
  refine ⟨?_, Or.inl ?_, ?_, fun altair => (notAltair altair).elim,
    fun _ member => by simp [emptyGenesisState] at member,
    fun electra => (notElectra electra).elim, fun electra => (notElectra electra).elim, ?_,
    fun capella => (never (by decide) capella).elim,
    fun electra => (notElectra electra).elim, fun electra => (notElectra electra).elim, ?_⟩
  all_goals simp [balanceSum, pendingDepositSum, effectiveBalanceSum, registryLoad,
    slashedBalanceSum, emptyGenesisState, notElectra]

/-- On mainnet, from the empty state at genesis, every slot advance before Altair succeeds.

So the hypotheses of the mainnet theorem can hold together, with an empty registry before Altair.
-/
theorem processSlotsAcross_exists_ok_emptyGenesisState {slot : Slot} (later : 0 < slot.toNat)
    (beforeAltair : slot.toNat / 32 < 74240) (genesisTime : UInt64) (eth1BlockHash : Hash32)
    (depositCount : UInt64) (bodyRoot : Root) :
    ∃ after, processSlotsAcross Config.mainnet checks
      ⟨.phase0, emptyGenesisState (preset := Preset.mainnet) Config.mainnet (by decide)
        genesisTime eth1BlockHash depositCount bodyRoot⟩ slot = .ok after := by
  have before : Fork.phase0 < .altair := by decide
  have slot0 : (emptyGenesisState (preset := Preset.mainnet) Config.mainnet before genesisTime
      eth1BlockHash depositCount bodyRoot).slot.toNat = 0 := rfl
  have epoch : (getCurrentEpoch (emptyGenesisState (preset := Preset.mainnet) Config.mainnet
      before genesisTime eth1BlockHash depositCount bodyRoot)).toNat = 0 := by
    simp [getCurrentEpoch, computeEpochAtSlot, emptyGenesisState, GENESIS_SLOT]
  obtain ⟨signers, draws, sized, limit⟩ := runHypotheses_mainnet (checks := checks)
    (count := slot.toNat) (emptyGenesisState_quiet before genesisTime eth1BlockHash depositCount
      bodyRoot) (by rw [slot0, Nat.zero_add]; exact beforeAltair)
  have holds := runHolds_emptyGenesisState (preset := Preset.mainnet) (config := Config.mainnet)
    before (RunStart.mainnet 0) (2 ^ 57) genesisTime eth1BlockHash depositCount bodyRoot
  obtain ⟨after, computed, -⟩ := processSlotsAcross_exists_ok_mainnet (checks := checks)
    (forked := ⟨.phase0, emptyGenesisState Config.mainnet before genesisTime eth1BlockHash
      depositCount bodyRoot⟩) (slot := slot)
    (by rw [epoch]; exact Nat.zero_le _) (by rw [epoch]; exact holds)
    (UInt64.lt_iff_toNat_lt.mpr (by rw [slot0]; exact later))
    (by rw [epoch]; change slot.toNat / 32 ≤ 0 + 2250000; omega)
    (by rw [slot0, Nat.sub_zero]; exact signers)
    (by rw [slot0, Nat.sub_zero]; exact draws.drawsEnd fun fork => (drawFits_presets fork).1)
    (by rw [slot0, Nat.sub_zero]; exact sized)
    (by rw [slot0, Nat.sub_zero]; exact limit)
  exact ⟨after, computed⟩

end EthLib.Consensus
