module

public import EthLib.Consensus.Proofs.DirectSafety.LeakBudget
public import EthLib.Consensus.Proofs.DirectSafety.Apriori.PreElectraFlag

/-!
# The loss budget at every fork

The losses charged to the keys active at `x` fit the loss budget with the Gloas flag.

It holds also past Gloas, where the payload of the parent runs before each sweep.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Classical

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

noncomputable section

open EthLib.Consensus.DirectSafety.Internal

/-- The loss budget of a window from `x` through `high + 1`, with the Gloas flag.

A factor, 6 on mainnet, multiplies the slack, the penalties and the withdrawal budget.

The penalties and the withdrawal budget count once more, for escapes inside the downward band. -/
def lossBudgetWith (gloas : Bool) (x : ForkedBeaconState preset) (high : Nat) : Nat :=
  (preset.EFFECTIVE_BALANCE_INCREMENT.toNat / preset.downwardBand + 2) *
      (Apriori.startSlack x +
        Apriori.windowPenaltiesWith (config := config) gloas x high (driftHorizon x high + 1) +
        Apriori.withdrawalBudgetWith (config := config) gloas x high) +
    (Apriori.windowPenaltiesWith (config := config) gloas x high (driftHorizon x high + 1) +
      Apriori.withdrawalBudgetWith (config := config) gloas x high)

/-- The loss budget is the loss budget with the Gloas flag off. -/
theorem lossBudget_eq_lossBudgetWith_false (x : ForkedBeaconState preset) (high : Nat) :
    lossBudget (config := config) x high = lossBudgetWith (config := config) false x high :=
  rfl

/-- From Electra, the penalties of the unslashed keys active at `x` fit the window. -/
private theorem active_penalties_le {gloas : Bool} {g x y : ForkedBeaconState preset}
    -- A run from `g` to `x`, and a tail from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    -- The branch is supported up to `high`, with the Gloas flag `gloas`.
    (supported : Apriori.Internal.SupportedWith gloas shared tail high)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The state `x` is at Electra or later.
    (electra : .pectra ≤ x.fork)
    -- The tail records `events` for its steps that start by the epoch `high + 1`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    -- Sum the penalty debits of the events over the keys active and unslashed at `x`.
    ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map fun i =>
      (events.map (unslashedPenaltyDebit x i.toNat)).sum).sum ≤
      -- That sum is at most the penalties of the window over the drift horizon plus one epoch.
      Apriori.windowPenaltiesWith (config := config) gloas x high (driftHorizon x high + 1) := by
  obtain ⟨-, -, -, -, -, endEpoch, -, -⟩ := id supported
  rw [sum_map_sum_comm _ events fun (i : ValidatorIndex) => unslashedPenaltyDebit x i.toNat]
  have horizon : Apriori.Internal.ix x y + 1 ≤ driftHorizon x high + 1 := by
    unfold Apriori.Internal.ix driftHorizon
    omega
  exact (Apriori.Internal.penaltyProducer_electraWith shared tail high gloas supported twoSlots
    electra events replayed).trans (Apriori.Internal.penalties_monotoneWith gloas x high horizon)

/-- From Electra, the pending partials of the keys active at `x` fit the withdrawal budget. -/
private theorem active_partials_le {gloas : Bool} {g x y : ForkedBeaconState preset}
    -- A run from `g` to `x`, and a tail from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    -- The branch is supported up to `high`, with the Gloas flag `gloas`.
    (supported : Apriori.Internal.SupportedWith gloas shared tail high)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The state `x` is at Electra or later.
    (electra : .pectra ≤ x.fork)
    -- The tail records `events` for its steps that start by the epoch `high + 1`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    -- Sum the pending partial withdrawal debits of the events over the keys active at `x`.
    ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map fun i =>
      (events.map (Apriori.Internal.floorPartialDebit (UInt64.ofNat i.toNat))).sum).sum ≤
      -- That sum is at most the withdrawal budget of the window, with the Gloas flag.
      Apriori.withdrawalBudgetWith (config := config) gloas x high := by
  obtain ⟨genesis, parameters, caps, aligned, flag, endEpoch, guard, small, pq⟩ :=
    id supported
  have xIndexable := (run_justified_separated shared genesis).1.registryIndexable
  rw [active_sum_eq x xIndexable fun n =>
    (events.map (Apriori.Internal.floorPartialDebit (UInt64.ofNat n))).sum]
  refine (Apriori.Internal.stopped_partial_occurrences_any_fork shared genesis tail pq.1
    endEpoch replayed _ (fun _ => events) (fun n member => ?_)
    fun _ _ => List.prefix_refl _).trans ?_
  · obtain ⟨v, found, _⟩ := active_position x xIndexable member
    exact (Array.getElem?_eq_some_iff.mp found).1
  have unit := Apriori.Internal.ceiling_unit_of_guardWith shared genesis pq.sharedKeys aligned
    electra guard
  exact Apriori.Internal.run_partials_le_paid_of_endpoint_floorOn shared genesis tail electra
    gloas flag pq high endEpoch guard aligned unit
    (pq.others genesis caps aligned electra gloas twoSlots high guard)
    (fun head rest headFlag before total read =>
      Apriori.Internal.floor_all_runs_electraWith shared genesis parameters caps aligned gloas
        guard electra twoSlots head headFlag
        (fun later => (registryGrows_of_chainSteps rest.chainSteps).trans
          (small (Nat.le_trans later (fork_le_of_chainSteps rest.chainSteps))))
        (pq.before head rest) (by omega) total read)
    replayed

/-- With the Gloas flag, the losses of the unslashed keys active at `x` fit the budget. -/
theorem lossCorrection_le_lossBudgetWith {gloas : Bool} {g x y : ForkedBeaconState preset}
    -- A run from `g` to `x`, and a tail from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    -- The branch is supported up to `high`, with the Gloas flag `gloas`.
    (supported : Apriori.Internal.SupportedWith gloas shared tail high)
    -- An epoch has at least two slots, so no epoch of the window reaches the far future.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The increment of the preset is positive and at most its upward band.
    (bands : preset.IncrementWithinUpwardBand)
    -- The tail records `events` for its steps that start by the epoch `high + 1`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    -- The losses of the unslashed keys active at `x` are at most the budget through `high + 1`.
    lossCorrection x events ≤ lossBudgetWith (config := config) gloas x high := by
  obtain ⟨genesis, parameters, caps, aligned, -, endEpoch, guard, -⟩ := id supported
  by_cases pre : x.fork < .pectra
  · -- Before Electra the branch ends before Electra, and the budget does not read the flag.
    have early : y.fork < .pectra :=
      (Apriori.Internal.regime_of_supportedWith shared tail supported).resolve_left
        (Nat.not_le_of_gt pre)
    have bound := lossCorrection_le_lossBudget shared tail
      ⟨genesis, parameters, caps, aligned, Nat.lt_trans early (by decide), endEpoch,
        (Apriori.aprioriGuardAtWith_iff_false_of_pre gloas pre).mp guard⟩ twoSlots bands replayed
    unfold lossBudgetWith
    rw [Apriori.windowPenaltiesWith_eq_false_of_pre gloas pre guard,
      Apriori.withdrawalBudgetWith_eq_false_of_pre gloas pre guard]
    exact bound
  have electra : .pectra ≤ x.fork := Nat.le_of_not_lt pre
  unfold lossBudgetWith
  exact lossCorrection_le_of_activeWith shared tail supported twoSlots bands replayed
    (active_penalties_le shared tail supported twoSlots electra replayed)
    (active_partials_le shared tail supported twoSlots electra replayed)

/-- A run from `x` has a prefix that ends by epoch `high + 2`.

It is no later in fork and its registry is no larger.

The events of the run up to `high` are those of the prefix up to `high + 1`. -/
private theorem exists_cut_balanceEvents {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (high : Nat)
    (start : (getCurrentEpoch x.state).toNat ≤ high + 1) :
    ∃ (m : ForkedBeaconState preset) (pre : Run config checks x m),
      m.fork ≤ y.fork ∧ m.state.validators.data.size ≤ y.state.validators.data.size ∧
        (getCurrentEpoch m.state).toNat ≤ high + 2 ∧
        pre.balanceEvents (high + 1) = tail.balanceEvents high := by
  induction tail with
  | nil => exact ⟨x, .nil, Nat.le_refl _, Nat.le_refl _, by omega, rfl⟩
  | @snoc m n pre step ih =>
    by_cases inside : (getCurrentEpoch m.state).toNat ≤ high + 1
    · -- The step starts by epoch `high + 1`, so both horizons read it.
      refine ⟨n, pre.snoc step, Nat.le_refl _, Nat.le_refl _,
        step.chainStep.epoch_le_succ.trans (by omega), ?_⟩
      have later : (getCurrentEpoch m.state).toNat ≤ high + 1 + 1 := by omega
      have same := Apriori.Internal.balanceEvents_eq_of_endpoint_le pre inside later
      simp only [Run.balanceEvents, ← same, inside, later, ↓reduceIte]
    · -- The step starts after epoch `high + 1`, so the horizon `high` drops it.
      obtain ⟨k, cut, forkLe, sizeLe, endEpoch, same⟩ := ih
      refine ⟨k, cut, Nat.le_trans forkLe step.chainStep.fork_le,
        sizeLe.trans step.chainStep.registryGrows, endEpoch, ?_⟩
      simp only [same, Run.balanceEvents, inside, ↓reduceIte, bind_pure]

/-- Under the flagged guard through `high + 2`, losses read up to `high` fit the budget there. -/
theorem lossCorrection_le_lossBudgetWith_of_guard {g x y : ForkedBeaconState preset}
    -- A run from `g` to `x`, and a tail from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- With the Gloas flag off, the run ends before Gloas.
    (gloas : Bool) (flag : gloas = false → y.fork < .glamsterdam)
    -- From Gloas, the registry at `y` has at most `2^40` keys, the flag of a builder index.
    (room : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    -- The run meets the guard of PQ.
    (pq : Apriori.Internal.PqGuard shared tail)
    -- The run starts by epoch `high + 1`.
    (startEpoch : (getCurrentEpoch x.state).toNat ≤ high + 1)
    -- The guard of the window, one epoch longer than the events read.
    (guard : Apriori.aprioriGuardAtWith config gloas x (high + 1))
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The increment of the preset is positive and at most its upward band.
    (bands : preset.IncrementWithinUpwardBand)
    -- The tail records `events` for its steps that start by the epoch `high + 1`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    -- The losses of the unslashed keys active at `x` are at most the budget through `high + 2`.
    lossCorrection x events ≤ lossBudgetWith (config := config) gloas x (high + 1) := by
  -- Cut the run after its last step that starts by epoch `high + 1`.
  obtain ⟨m, pre, forkLe, sizeLe, endEpoch, same⟩ :=
    exists_cut_balanceEvents tail high startEpoch
  exact lossCorrection_le_lossBudgetWith shared pre
    ⟨genesis, parameters, caps, aligned, fun off => Nat.lt_of_le_of_lt forkLe (flag off),
      endEpoch, guard, fun later => sizeLe.trans (room (Nat.le_trans later forkLe)),
      ⟨pq.1.prefix forkLe, shared.not_legacyKeyCollision_append pre pq.sharedKeys
        (pq.1.prefix forkLe), fun late => pq.2.2.1 (Nat.le_trans late forkLe),
        fun late => pq.2.2.2 (Nat.le_trans late forkLe)⟩⟩
    twoSlots bands (same.trans replayed)

end

end EthLib.Consensus.DirectSafety
