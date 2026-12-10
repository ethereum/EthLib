module

public import EthLib.Consensus.Proofs.AccountablePq.PqEntryAdjacent
public import EthLib.Consensus.Proofs.AccountablePq.PqEntryCohort
public import EthLib.Consensus.Proofs.AccountablePq.PqEntryCount
public import EthLib.Consensus.Proofs.AccountablePq.PqEntryCredits
public import EthLib.Consensus.Proofs.AccountablePq.PqEntryEnvelope
public import EthLib.Consensus.Proofs.AccountablePq.PqEntryFunding
public import EthLib.Consensus.Proofs.AccountablePq.PqEntryGrowth
public import EthLib.Consensus.Proofs.AccountablePq.PqEntryQueues
public import EthLib.Consensus.Proofs.AccountablePq.PqEntryScore
public import EthLib.Consensus.Proofs.AccountablePq.PqEntrySlashed
public import EthLib.Consensus.Proofs.AccountablePq.PqEntrySources

import all EthLib.Consensus.Proofs.AccountablePq.PqEntryUpgrade

/-!
# The record of the PQ entry state, read at the split state

Each number of the record is read at a split state `x` before PQ, for a window through `high + 1`.

It bounds one observable of the state where a branch from `x` enters PQ.

Where a number can grow in the window, the record reads its value at `x` and adds its growth.

The stake that the branch slashes is not read at `x`: a number `s0` stands for it.

The upgrade to PQ runs at the first slot of the PQ fork epoch.

So the PQ entry epoch is known at `x`.

The guard and the bound are those of the envelope at the horizon from that epoch.

So the a priori drift at the PQ entry state is at most that bound, unless the branch slashes more.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Apriori

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The numbers read at the split state -/

/-- The activations that the window from `x` admits, with the scheduled ones at `x`. -/
noncomputable def entryActivations (config : Config) (x : ForkedBeaconState preset)
    (high : Nat) : Nat :=
  windowActivationsWith preset config true (referenceCount x) (scheduledActivationCount x)
    (unassignedPreStake x) (fundingCarry x) (driftHorizon x high) 0

/-- The active keys at `x` plus the activations that the window admits. -/
noncomputable def entryKeys (config : Config) (x : ForkedBeaconState preset)
    (high : Nat) : Nat :=
  referenceCount x + entryActivations config x high

/-- The unassigned stake and the deposit carry at `x`, plus the deposit cap of each epoch. -/
noncomputable def entryFunding (config : Config) (x : ForkedBeaconState preset)
    (high : Nat) : Nat :=
  unassignedPreStake x + fundingCarry x + depositCapFor config true * driftHorizon x high

/-- The stake neither active nor exited: the funding plus the largest cap per activation. -/
noncomputable def entryPreActive (config : Config) (x : ForkedBeaconState preset)
    (high : Nat) : Nat :=
  entryFunding config x high + preset.largestEffectiveBalance * entryActivations config x high

/-- The exit carry: the larger of the carry at `x` and the exit churn at the last ceiling. -/
noncomputable def entryExitCarry (config : Config) (x : ForkedBeaconState preset)
    (high : Nat) : Nat :=
  max (exitBalanceCarry x) (exitCapFor preset config true
    (stakeCeilingAtWith config true x high (driftHorizon x high + 1)))

/-- The consolidation carry: the larger of the carry at `x` and the churn at the last ceiling. -/
noncomputable def entryConsolidationCarry (config : Config) (x : ForkedBeaconState preset)
    (high : Nat) : Nat :=
  max (consolidationBalanceCarry x) (consolidationChurnFor preset config true
    (stakeCeilingAtWith config true x high (driftHorizon x high + 1)))

/-- The slashed stake: the caps slashed at `x`, plus `s0` for the stake that the branch slashes. -/
noncomputable def entrySlashed (x : ForkedBeaconState preset) (s0 : Nat) : Nat :=
  slashedCaps x + s0

/-- The unslashed exits that the window schedules, from the queues at `x`. -/
noncomputable def entryScheduledExits (config : Config) (x : ForkedBeaconState preset)
    (high : Nat) : Nat :=
  scheduledExitStake x (driftHorizon x high) + gainBudgetWith (config := config) true x high +
    lossBudgetWith (config := config) true x high +
    (exitBalanceCarry x + consolidationBalanceCarry x +
      (driftHorizon x high + 2 - (exitQueueStart x - (getCurrentEpoch x.state).toNat)) *
        exitCapFor preset config true
          (stakeCeilingAtWith config true x high (driftHorizon x high + 1)) +
      (driftHorizon x high + 2 -
          (consolidationQueueStart x - (getCurrentEpoch x.state).toNat)) *
        consolidationChurnFor preset config true
          (stakeCeilingAtWith config true x high (driftHorizon x high + 1)))

/-- The stake whose exit the upgrade to PQ moves.

It is the unregistered stake and the drift at `x`, the slashed stake and the pre-active stake. -/
noncomputable def entryMoved (config : Config) (x : ForkedBeaconState preset) (high s0 : Nat) :
    Nat :=
  unregisteredStake x + forkDrift (config := config) x high + entrySlashed x s0 +
    entryPreActive config x high

/-- The stake active only at the previous epoch of the PQ entry state. -/
noncomputable def entryPreviousOnly (config : Config) (x : ForkedBeaconState preset)
    (high s0 : Nat) : Nat :=
  scheduledExitStake x (driftHorizon x high) + gainBudgetWith (config := config) true x high +
    lossBudgetWith (config := config) true x high + queueChargeBound config true x high +
    entrySlashed x s0 + entryMoved config x high s0

/-- The record of the PQ entry state, read at `x` with `s0` for the stake the branch slashes.

The floor removes `s0`, three times the drift at `x` and twice the unregistered stake at `x`. -/
noncomputable def pqEntryRecord (config : Config) (x : ForkedBeaconState preset)
    (high s0 : Nat) : PqEntryCeilings where
  unslashed := Models.stake (indexWeight x.state) (unslashedIndices x.state) - s0 -
    (3 * forkDrift (config := config) x high + 2 * unregisteredStake x)
  count := entryKeys config x high
  scheduled := entryKeys config x high
  pending := entryFunding config x high
  carry := entryFunding config x high
  inactive := exitedSlashableCount x + entryKeys config x high +
    x.state.validators.data.toList.countP (fun v => v.activationEpoch == FAR_FUTURE_EPOCH) +
    driftHorizon x high * (preset.SLOTS_PER_EPOCH.toNat * preset.MAX_DEPOSITS.toNat +
      preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat)
  funded := stakeCeilingAtWith config true x high (driftHorizon x high + 1) +
    entryPreviousOnly config x high s0
  score := startInactivityScore config x +
    config.INACTIVITY_SCORE_BIAS.toNat * (high + 1 - (getCurrentEpoch x.state).toNat)
  slack := startSlack x + lossBudgetWith (config := config) true x high +
    entryActivations config x high * preset.downwardBand + entrySlashed x s0
  penalised := entrySlashed x s0
  exits := entryScheduledExits config x high + entrySlashed x s0
  partials := duePartialWithdrawals x (driftHorizon x high) + exitBalanceCarry x +
    (driftHorizon x high - (exitQueueStart x - (getCurrentEpoch x.state).toNat)) *
      exitCapFor preset config true
        (stakeCeilingAtWith config true x high (driftHorizon x high + 1))
  queued := entryExitCarry config x high + entryConsolidationCarry config x high
  exitCarry := entryExitCarry config x high
  consolidationCarry := entryConsolidationCarry config x high
  preActive := entryPreActive config x high
  cappedExcess := initialCappedExcess x + gainBudgetWith (config := config) true x high +
    entryActivations config x high * preset.upwardBand
  credits := gainBudgetWith (config := config) true x high +
    lossBudgetWith (config := config) true x high + queueChargeBound config true x high
  sourceExcess := preset.upwardBand * (pendingConsolidationCount x +
    preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat * preset.SLOTS_PER_EPOCH.toNat *
      (driftHorizon x high + 1))
  adjacent := (entryScheduledExits config x high + entrySlashed x s0) +
    entryPreviousOnly config x high s0 + entryPreActive config x high + entryMoved config x high s0
  previousOnly := entryPreviousOnly config x high s0
  cohort := exitCohortGrowth x high + 2 * lossBudgetWith (config := config) true x high +
    (2 + (entryExitCarry config x high + entryConsolidationCarry config x high) /
        cohortFloor config x high) *
      (preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat - 2 * cohortFloor config x high)
  base := stakeCeilingAtWith config true x high (driftHorizon x high + 1) + slashableBase x +
    gainBudgetWith (config := config) true x high + entryFunding config x high

/-- The horizon of the window through `high + 1` from the PQ fork epoch. -/
def pqEntryHorizon (config : Config) (high : Nat) : Nat :=
  high + 2 - config.PQ_FORK_EPOCH.toNat

/-- The guard of the record at the horizon from the PQ fork epoch.

It asks nothing when the window ends before that epoch. -/
def PqEntryGuards (config : Config) (x : ForkedBeaconState preset) (high s0 : Nat) : Prop :=
  config.PQ_FORK_EPOCH.toNat ≤ high + 1 →
    (pqEntryRecord config x high s0).Guard (preset := preset) (config := config)
      (pqEntryHorizon config high)

/-- The envelope of the record at the horizon from the PQ fork epoch.

It is zero when the window ends before that epoch, since no branch then enters PQ in it. -/
noncomputable def pqEntryBound (config : Config) (x : ForkedBeaconState preset)
    (high s0 : Nat) : Nat :=
  if config.PQ_FORK_EPOCH.toNat ≤ high + 1 then
    (pqEntryRecord config x high s0).envelope (preset := preset) (config := config)
      (pqEntryHorizon config high)
  else 0

/-! ## The record bounds the PQ entry state -/

/-- The upgrade to PQ keeps the withdrawable epoch of a slashed validator. -/
private theorem withdrawableEpoch_of_migrated {pre : BeaconState preset .hegota}
    {index : ValidatorIndex} {v w : Validator} (holds : PqMigrated config pre index v w)
    (slashed : v.slashed = true) : w.withdrawableEpoch = v.withdrawableEpoch := by
  unfold PqMigrated at holds
  split at holds
  · subst holds
    rfl
  · obtain ⟨-, rfl⟩ := holds
    simp [slashed]

/-- The upgrade to PQ keeps the slashed stake not yet withdrawable. -/
private theorem slashedLockedStake_upgradeToPq {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (upgraded : upgradeToPq config pre = .ok post) :
    slashedLockedStake (⟨.hegota, pre⟩ : ForkedBeaconState preset) =
      slashedLockedStake (⟨.pq, post⟩ : ForkedBeaconState preset) := by
  have size := upgradeToPq_validators_size upgraded
  unfold slashedLockedStake
  dsimp only
  rw [getCurrentEpoch_upgradeToPq upgraded]
  congr 1
  refine List.ext_getElem (by simp [size]) fun i h₁ h₂ => ?_
  simp only [List.getElem_map, Array.getElem_toList]
  have inside : i < pre.validators.data.size := by simpa using h₁
  have inside' : i < post.validators.data.size := by simpa using h₂
  have holds := migrated_getElem upgraded i inside inside'
  obtain ⟨balance, flag, -⟩ := migrated_facts holds
  simp only [balance, flag]
  -- A slashed validator keeps its withdrawable epoch.
  by_cases slashed : pre.validators.data[i].slashed = true
  · simp only [withdrawableEpoch_of_migrated holds slashed]
  · simp [slashed]

/-- A value of a list is at most the right fold of `max` over the list. -/
private theorem le_foldr_max (f : Nat → Nat) :
    ∀ {l : List Nat} {a : Nat}, a ∈ l → f a ≤ (l.map f).foldr max 0
  | b :: l, a, member => by
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp member with rfl | rest
    · exact le_max_left _ _
    · exact (le_foldr_max f rest).trans (le_max_right _ _)

/-- The slot that enters PQ is the first slot of the PQ fork epoch. -/
theorem getCurrentEpoch_of_enterPq {s t : ForkedBeaconState preset}
    (crossing : advanceSlotAcross config checks s = .ok t) (early : s.fork < .pq)
    (entered : .pq ≤ t.fork) : getCurrentEpoch t.state = config.PQ_FORK_EPOCH := by
  sorry

open Classical in
/-- The record bounds the state where a branch from `x` enters PQ.

The branch slashes at most `s0`, both at `x` and at that state. -/
theorem pqEntryRecord_bounds {g x s t : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `s`.
    (shared : Run config checks g x) (first : Run config checks x s)
    (genesis : Genesis config checks g)
    -- The preset meets the parameters of the bound and orders its caps.
    --
    -- Its largest effective balances are whole numbers of increments.
    --
    -- It has at least two slots per epoch, and a positive largest effective balance.
    (parameters : Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (positive : 0 < preset.MAX_EFFECTIVE_BALANCE.toNat)
    -- One increment is within the upward band, and the activation balance within the cap.
    (bands : preset.IncrementWithinUpwardBand) (activation : ActivationWithinMaxEffective preset)
    -- The withdrawal delay is positive, so a slashing assigns an exit.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The start is from Electra, and the slot after `s` enters PQ at `t`.
    (electra : .pectra ≤ x.fork)
    (ok : advanceSlotAcross config checks s = .ok t) (early : s.fork < .pq)
    (entered : .pq ≤ t.fork)
    -- Assume that the registry at `t` has at most `2^40` keys.
    (room : t.state.validators.data.size ≤ 2 ^ 40) {high s0 : Nat}
    -- The epoch of `t` is at most `high + 1`, and the window ends before the far future.
    (window : (getCurrentEpoch t.state).toNat ≤ high + 1)
    (below : high + 3 < FAR_FUTURE_EPOCH.toNat)
    -- Assume that no two keys derive one legacy key at the upgrade to PQ.
    (keys : ¬ LegacyKeyCollision ((shared.append first).snoc (.slot ok)).legacyKeys)
    -- Assume that each consolidation backlog of the run before PQ fits the unregistered delay.
    (backlog : (shared.append first).ConsolidationBacklogsBounded)
    -- The guard of the window holds at `x`, and the floor of the exiting keys is positive.
    (guard : forkGuardAt config x high) (floor : CohortFloorPositive config x high)
    -- Assume that the Heze state that the upgrade to PQ reads keeps the registrations of `x`.
    (kept : ∀ pre : BeaconState preset .hegota,
      advanceSlotAcross config.withoutPq checks s = .ok ⟨.hegota, pre⟩ →
        RegistrationsKeptAt x pre)
    -- The indices that the branch slashes weigh at most `s0` at `x` and at `t`.
    --
    -- At `t` only the indices not slashed at `x` count.
    (fewAtX : Models.stake (indexWeight x.state)
      ((unslashedIndices x.state).filter ((first.snoc (.slot ok)).SlashingEvidenceAt ·)) ≤ s0)
    (fewAtT : namedStake t.state (fun i =>
      (first.snoc (.slot ok)).SlashingEvidenceAt i ∧ ¬ SlashedIndex x.state i) ≤ s0) :
    (pqEntryRecord config x high s0).Bounds (config := config) t high := by
  sorry

open Classical in
/-- Under the guards of the record, the drift at the PQ entry state is within the bound.

The branch slashes at most `s0`, both at `x` and at that state. -/
theorem forkDrift_le_pqEntryBound {g x s t : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `s`.
    (shared : Run config checks g x) (first : Run config checks x s)
    (genesis : Genesis config checks g)
    -- The preset meets the parameters of the bound and orders its caps.
    --
    -- Its largest effective balances are whole numbers of increments.
    --
    -- It has at least two slots per epoch, and a positive largest effective balance.
    (parameters : Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (positive : 0 < preset.MAX_EFFECTIVE_BALANCE.toNat)
    -- One increment is within the upward band, and the activation balance within the cap.
    (bands : preset.IncrementWithinUpwardBand) (activation : ActivationWithinMaxEffective preset)
    -- The withdrawal delay is positive, so a slashing assigns an exit.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The start is from Electra, and the slot after `s` enters PQ at `t`.
    (electra : .pectra ≤ x.fork)
    (ok : advanceSlotAcross config checks s = .ok t) (early : s.fork < .pq)
    (entered : .pq ≤ t.fork)
    -- Assume that the registry at `t` has at most `2^40` keys.
    (room : t.state.validators.data.size ≤ 2 ^ 40) {high s0 : Nat}
    -- The epoch of `t` is at most `high + 1`, and the window ends before the far future.
    (window : (getCurrentEpoch t.state).toNat ≤ high + 1)
    (below : high + 3 < FAR_FUTURE_EPOCH.toNat)
    -- Assume that no two keys derive one legacy key at the upgrade to PQ.
    (keys : ¬ LegacyKeyCollision ((shared.append first).snoc (.slot ok)).legacyKeys)
    -- Assume that each consolidation backlog of the run before PQ fits the unregistered delay.
    (backlog : (shared.append first).ConsolidationBacklogsBounded)
    -- The guard of the window holds at `x`, and the floor of the exiting keys is positive.
    (guard : forkGuardAt config x high) (floor : CohortFloorPositive config x high)
    -- The guard of the record holds at the horizon from the PQ fork epoch.
    (guards : PqEntryGuards config x high s0)
    -- Assume that the Heze state that the upgrade to PQ reads keeps the registrations of `x`.
    (kept : ∀ pre : BeaconState preset .hegota,
      advanceSlotAcross config.withoutPq checks s = .ok ⟨.hegota, pre⟩ →
        RegistrationsKeptAt x pre)
    -- The indices that the branch slashes weigh at most `s0` at `x` and at `t`.
    --
    -- At `t` only the indices not slashed at `x` count.
    (fewAtX : Models.stake (indexWeight x.state)
      ((unslashedIndices x.state).filter ((first.snoc (.slot ok)).SlashingEvidenceAt ·)) ≤ s0)
    (fewAtT : namedStake t.state (fun i =>
      (first.snoc (.slot ok)).SlashingEvidenceAt i ∧ ¬ SlashedIndex x.state i) ≤ s0) :
    forkDrift (config := config) t high ≤ pqEntryBound config x high s0 := by
  sorry

end EthLib.Consensus.DirectSafety
