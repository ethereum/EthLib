module

public import EthLib.Consensus.Proofs.DirectSafety.LeakFloor

/-!
# The loss budget

The losses that the source envelope charges to the keys active at `x` fit a budget.

The budget reads only `x` and the window.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Classical

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

noncomputable section

namespace Internal

/-- A sum over the indices active at `x` is a sum over their positions. -/
theorem active_sum_eq (x : ForkedBeaconState preset) (indexable : x.state.RegistryIndexable)
    (f : Nat → Nat) :
    ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map fun i => f i.toNat).sum =
      ∑ n ∈ ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map
        UInt64.toNat).toFinset, f n := by
  have sorted := getActiveValidatorIndices_sorted_of_indexable indexable (getCurrentEpoch x.state)
  -- Strictly increasing positions are distinct.
  have unique : ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map
      UInt64.toNat).Nodup :=
    (sorted.map UInt64.toNat fun _ _ less => UInt64.lt_iff_toNat_lt.mp less).imp
      fun less => Nat.ne_of_lt less
  rw [List.sum_toFinset _ unique, List.map_map]
  rfl

/-- A position of an index active at `x` holds a validator active at `x`. -/
theorem active_position (x : ForkedBeaconState preset)
    (indexable : x.state.RegistryIndexable)
    {n : Nat} (member : n ∈ ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map
      UInt64.toNat).toFinset) :
    ∃ v, x.state.validators.data[n]? = some v ∧
      isActiveValidator v (getCurrentEpoch x.state) = true := by
  obtain ⟨i, inside, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
  exact (mem_getActiveValidatorIndices_of_indexable indexable).mp inside

/-- The penalty debit of a key that is unslashed at `x`, and zero for any other key. -/
def unslashedPenaltyDebit (x : ForkedBeaconState preset) (n : Nat) :
    BalanceEvent preset → Nat := fun e =>
  if (x.state.validators.data[n]?.map (·.slashed)).getD true then 0
    else Apriori.Internal.floorPenaltyDebit n e

/-- For a key unslashed at `x`, it is the penalty debit. -/
private theorem unslashedPenaltyDebit_eq {x : ForkedBeaconState preset} {n : Nat} {v : Validator}
    (found : x.state.validators.data[n]? = some v) (unslashed : v.slashed = false) :
    unslashedPenaltyDebit x n = Apriori.Internal.floorPenaltyDebit n := by
  funext e
  simp [unslashedPenaltyDebit, found, unslashed]

/-- The charge of an active key: a multiple of its slack and debits, plus its debits. -/
private theorem keyLoss_le_debits {gloas : Bool} {g x y : ForkedBeaconState preset}
    -- A run from `g` to `x`, and a tail from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    -- The branch is supported up to `high`, with the Gloas flag `gloas`.
    (supported : Apriori.Internal.SupportedWith gloas shared tail high)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The increment is positive and at most the upward band.
    (bands : preset.IncrementWithinUpwardBand)
    -- The tail records `events` for its steps that start by the epoch `high + 1`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- The index `i` holds the validator `v` at `x`.
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    -- That validator is active at the current epoch of `x`.
    (active : isActiveValidator v (getCurrentEpoch x.state) = true) :
    -- The loss of the key over the events is at most the sum of two terms.
    keyLoss x i events ≤
      -- The first term has the increment over the downward band, plus 2, as its multiplier.
      (preset.EFFECTIVE_BALANCE_INCREMENT.toNat / preset.downwardBand + 2) *
          -- It multiplies the slack of the key at `x`, its penalty and partial withdrawal debits.
          ((effectiveAt x i - actualBalanceAt x i) +
            (events.map (Apriori.Internal.floorPenaltyDebit i)).sum +
            (events.map (Apriori.Internal.floorPartialDebit (UInt64.ofNat i))).sum) +
        -- The second term is those debits: an escape inside the band pays its increment from them.
        ((events.map (Apriori.Internal.floorPenaltyDebit i)).sum +
          (events.map (Apriori.Internal.floorPartialDebit (UInt64.ofNat i))).sum) := by
  obtain ⟨-, -, -, -, -, -, guard, -⟩ := id supported
  have positive : 0 < preset.downwardBand := guard.2.2.2.2.2.1
  have floor := escapeDrop_le_floorWith shared tail supported twoSlots replayed i v found active
  have paid := increment_lt_debits_of_escapesWith shared tail supported twoSlots bands replayed i
    v found active
  -- One increment is less than the multiple of the band above it.
  have above := Nat.lt_mul_div_succ preset.EFFECTIVE_BALANCE_INCREMENT.toNat positive
  generalize preset.EFFECTIVE_BALANCE_INCREMENT.toNat / preset.downwardBand = q at above ⊢
  generalize (events.map (Apriori.Internal.floorPenaltyDebit i)).sum = P at paid floor ⊢
  generalize (events.map (Apriori.Internal.floorPartialDebit (UInt64.ofNat i))).sum = Q
    at paid floor ⊢
  -- The deficit is at most the slack and the debits.
  have deficit : effectiveAt x i + escapeDrop i events - actualBalanceAt x i ≤
      (effectiveAt x i - actualBalanceAt x i) + P + Q := by
    omega
  unfold keyLoss
  generalize effectiveAt x i + escapeDrop i events - actualBalanceAt x i = d at deficit ⊢
  generalize (effectiveAt x i - actualBalanceAt x i) + P + Q = S at deficit ⊢
  have spread : (q + 2) * S = (q + 1) * S + S := by ring
  rw [spread]
  dsimp only
  split_ifs with zero band
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · by_cases low : d ≤ preset.downwardBand
    · -- Inside the downward band, the key escaped, and its debits pay the increment.
      have escaped : Escapes x i events := Classical.byContradiction fun calm => band ⟨low, calm⟩
      have more := paid escaped
      omega
    · -- Below the downward band, the multiple of the deficit covers the increment.
      have grows : preset.downwardBand * (q + 1) ≤ (q + 1) * S := by
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_left _ (by omega)
      omega

/-- With the Gloas flag, the losses of the unslashed keys active at `x` fit bounds on their sums. -/
theorem lossCorrection_le_of_activeWith {gloas : Bool} {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    -- The branch is supported up to `high`, with the Gloas flag `gloas`.
    (supported : Apriori.Internal.SupportedWith gloas shared tail high)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The increment of the preset is positive and at most its upward band.
    (bands : preset.IncrementWithinUpwardBand)
    {events : List (BalanceEvent preset)}
    -- The tail records `events` for its steps that start by the epoch `high + 1`.
    (replayed : tail.balanceEvents high = .ok events)
    {penaltyBound partialBound : Nat}
    -- The penalties of the unslashed keys active at `x` sum to at most `penaltyBound`.
    (penalties : ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map fun i =>
      (events.map (unslashedPenaltyDebit x i.toNat)).sum).sum ≤ penaltyBound)
    -- The pending partials paid to the keys active at `x` sum to at most `partialBound`.
    (partials : ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map fun i =>
      (events.map (Apriori.Internal.floorPartialDebit (UInt64.ofNat i.toNat))).sum).sum ≤
        partialBound) :
    -- The losses charged to the unslashed keys active at `x` are at most the sum below.
    lossCorrection x events ≤
      -- A factor multiplies the slack at `x` and the two bounds.
      (preset.EFFECTIVE_BALANCE_INCREMENT.toNat / preset.downwardBand + 2) *
          (Apriori.startSlack x + penaltyBound + partialBound) +
        -- The two bounds count once more.
        (penaltyBound + partialBound) := by
  obtain ⟨genesis, -, -, -, -, -, -, -⟩ := id supported
  have xIndexable := (run_justified_separated shared genesis).1.registryIndexable
  let paid : Nat → Nat := fun n =>
    (events.map (Apriori.Internal.floorPartialDebit (UInt64.ofNat n))).sum
  -- Each charge fits the slack and debits of its key.
  have each : ∀ i ∈ getActiveValidatorIndices x.state (getCurrentEpoch x.state),
      (match x.state.validators.data[i.toNat]? with
        | none => 0
        | some v => if v.slashed then 0 else keyLoss x i.toNat events) ≤
      (preset.EFFECTIVE_BALANCE_INCREMENT.toNat / preset.downwardBand + 2) *
          ((effectiveAt x i.toNat - actualBalanceAt x i.toNat) +
            (events.map (unslashedPenaltyDebit x i.toNat)).sum + paid i.toNat) +
        ((events.map (unslashedPenaltyDebit x i.toNat)).sum + paid i.toNat) := by
    intro i member
    obtain ⟨v, found, active⟩ :=
      (mem_getActiveValidatorIndices_of_indexable xIndexable).mp member
    cases slashed : v.slashed
    · have bound := keyLoss_le_debits shared tail supported twoSlots bands replayed i.toNat v
        found active
      rw [unslashedPenaltyDebit_eq found slashed]
      simpa only [paid, found, slashed, Option.map_some, Option.getD_some,
        Bool.false_eq_true, ↓reduceIte] using bound
    · simp only [found, slashed, ↓reduceIte]
      exact Nat.zero_le _
  -- Sum the charges of the keys and split the sum by bound.
  unfold lossCorrection
  refine (List.sum_le_sum each).trans ?_
  simp only [List.sum_map_add, List.sum_map_mul_left]
  unfold Apriori.startSlack
  gcongr

end Internal

open EthLib.Consensus.DirectSafety.Internal

/-- On a supported branch, the penalties of the unslashed keys active at `x` fit the window. -/
private theorem active_penalties_le {g x y : ForkedBeaconState preset}
    -- A run from `g` to `x`, and a tail from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    -- The branch is supported up to `high`, so its end is before Gloas.
    (supported : Apriori.Internal.Supported shared tail high)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The tail records `events` for its steps that start by the epoch `high + 1`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    -- Sum the penalty debits of the events over the keys active and unslashed at `x`.
    ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map fun i =>
      (events.map (unslashedPenaltyDebit x i.toNat)).sum).sum ≤
      -- That sum is at most the penalties of the window over the drift horizon plus one epoch.
      Apriori.windowPenalties (config := config) x high (driftHorizon x high + 1) := by
  obtain ⟨-, -, -, -, -, endEpoch, -⟩ := id supported
  rw [sum_map_sum_comm _ events fun (i : ValidatorIndex) => unslashedPenaltyDebit x i.toNat]
  have horizon : Apriori.Internal.ix x y + 1 ≤ driftHorizon x high + 1 := by
    unfold Apriori.Internal.ix driftHorizon
    omega
  exact (Apriori.Internal.penaltyProducer_proved shared tail high supported twoSlots events
    replayed).trans (Apriori.Internal.penalties_monotone x high horizon)

/-- On a supported branch, the pending partials of the keys active at `x` fit the budget. -/
private theorem active_partials_le {g x y : ForkedBeaconState preset}
    -- A run from `g` to `x`, and a tail from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    -- The branch is supported up to `high`, so its end is before Gloas.
    (supported : Apriori.Internal.Supported shared tail high)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The tail records `events` for its steps that start by the epoch `high + 1`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    -- Sum the pending partial withdrawal debits of the events over the keys active at `x`.
    ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map fun i =>
      (events.map (Apriori.Internal.floorPartialDebit (UInt64.ofNat i.toNat))).sum).sum ≤
      -- That sum is at most the withdrawal budget of the window.
      Apriori.withdrawalBudget (config := config) x high := by
  obtain ⟨genesis, -, -, -, early, endEpoch, -⟩ := id supported
  have xIndexable := (run_justified_separated shared genesis).1.registryIndexable
  rw [active_sum_eq x xIndexable fun n =>
    (events.map (Apriori.Internal.floorPartialDebit (UInt64.ofNat n))).sum]
  refine (Apriori.Internal.stopped_partial_occurrences shared genesis tail early endEpoch
    replayed _ (fun _ => events) (fun n member => ?_) fun _ _ => List.prefix_refl _).trans ?_
  · obtain ⟨v, found, _⟩ := active_position x xIndexable member
    exact (Array.getElem?_eq_some_iff.mp found).1
  rcases Apriori.Internal.regime_of_supported shared tail supported with electra | before
  · obtain ⟨-, parameters, caps, aligned, -, -, guard⟩ := id supported
    have unit := Apriori.Internal.ceiling_unit_of_guard shared genesis
      (Nat.lt_trans (Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) early)
        (by decide)) aligned electra guard
    exact Apriori.Internal.run_partials_le_paid_of_endpoint_floor shared genesis tail electra
      early high endEpoch guard aligned unit
      (fun head uEarly within found read =>
        Apriori.Internal.otherCredit_le_allowance_electra shared genesis head caps aligned
          electra uEarly twoSlots high within guard read)
      (fun head uEarly before total read =>
        Apriori.Internal.floor_all_runs_electra shared genesis parameters caps aligned guard
          electra twoSlots head uEarly (by omega) total read)
      replayed
  · rw [Apriori.Internal.pre_partial_zero shared tail high supported before replayed]
    exact Nat.zero_le _

/-- A run from `x` has a prefix, no later in fork, that ends by epoch `high + 2`.

The events of the run up to `high` are those of the prefix up to `high + 1`. -/
theorem _root_.EthLib.Consensus.Run.exists_cut_balanceEvents {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (high : Nat)
    (start : (getCurrentEpoch x.state).toNat ≤ high + 1) :
    ∃ (m : ForkedBeaconState preset) (pre : Run config checks x m),
      m.fork ≤ y.fork ∧ (getCurrentEpoch m.state).toNat ≤ high + 2 ∧
        pre.balanceEvents (high + 1) = tail.balanceEvents high := by
  induction tail with
  | nil => exact ⟨x, .nil, Nat.le_refl _, by omega, rfl⟩
  | @snoc m n pre step ih =>
    by_cases inside : (getCurrentEpoch m.state).toNat ≤ high + 1
    · -- The step starts by epoch `high + 1`, so both horizons read it.
      refine ⟨n, pre.snoc step, Nat.le_refl _,
        step.chainStep.epoch_le_succ.trans (by omega), ?_⟩
      have later : (getCurrentEpoch m.state).toNat ≤ high + 1 + 1 := by omega
      have same := Apriori.Internal.balanceEvents_eq_of_endpoint_le pre inside later
      simp only [Run.balanceEvents, ← same, inside, later, ↓reduceIte]
    · -- The step starts after epoch `high + 1`, so the horizon `high` drops it.
      obtain ⟨k, cut, forkLe, endEpoch, same⟩ := ih
      refine ⟨k, cut, Nat.le_trans forkLe step.chainStep.fork_le, endEpoch, ?_⟩
      simp only [same, Run.balanceEvents, inside, ↓reduceIte, bind_pure]

/-- The loss budget of a window from `x` through `high + 1`, read at `x` alone.

A factor, 6 on mainnet, multiplies the slack, the penalties and the withdrawal budget.

The penalties and the withdrawal budget count once more, for escapes inside the downward band. -/
def lossBudget (x : ForkedBeaconState preset) (high : Nat) : Nat :=
  (preset.EFFECTIVE_BALANCE_INCREMENT.toNat / preset.downwardBand + 2) *
      (Apriori.startSlack x +
        Apriori.windowPenalties (config := config) x high (driftHorizon x high + 1) +
        Apriori.withdrawalBudget (config := config) x high) +
    (Apriori.windowPenalties (config := config) x high (driftHorizon x high + 1) +
      Apriori.withdrawalBudget (config := config) x high)

/-- On a supported branch, the losses charged to the unslashed keys active at `x` fit the budget. -/
theorem lossCorrection_le_lossBudget {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    -- The branch is supported up to `high`, so its end is before Gloas.
    (supported : Apriori.Internal.Supported shared tail high)
    -- An epoch has at least two slots, so no epoch of the window reaches the far future.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The increment of the preset is positive and at most its upward band.
    (bands : preset.IncrementWithinUpwardBand)
    {events : List (BalanceEvent preset)}
    -- The tail records `events` for its steps that start by the epoch `high + 1`.
    (replayed : tail.balanceEvents high = .ok events) :
    -- The charged losses are at most the budget, which reads only `x` and the window.
    lossCorrection x events ≤ lossBudget (config := config) x high := by
  unfold lossBudget
  exact lossCorrection_le_of_activeWith shared tail supported.toWith twoSlots bands replayed
    (active_penalties_le shared tail supported twoSlots replayed)
    (active_partials_le shared tail supported twoSlots replayed)

/-- Under the guard through `high + 2`, the losses read up to `high` fit the budget there. -/
theorem lossCorrection_le_lossBudget_of_guard {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The run ends before Gloas.
    (early : y.fork < .glamsterdam)
    -- The run starts by epoch `high + 1`.
    (startEpoch : (getCurrentEpoch x.state).toNat ≤ high + 1)
    -- The guard of the window, one epoch longer than the events read.
    (guard : Apriori.aprioriGuardAt config x (high + 1))
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The increment of the preset is positive and at most its upward band.
    (bands : preset.IncrementWithinUpwardBand)
    {events : List (BalanceEvent preset)}
    -- The tail records `events` for its steps that start by the epoch `high + 1`.
    (replayed : tail.balanceEvents high = .ok events) :
    -- The charged losses are at most the budget of the window through `high + 2`.
    lossCorrection x events ≤ lossBudget (config := config) x (high + 1) := by
  -- Cut the run after its last step that starts by epoch `high + 1`.
  obtain ⟨m, pre, forkLe, endEpoch, same⟩ := tail.exists_cut_balanceEvents high startEpoch
  exact lossCorrection_le_lossBudget shared pre
    ⟨genesis, parameters, caps, aligned, Nat.lt_of_le_of_lt forkLe early, endEpoch, guard⟩
    twoSlots bands (same.trans replayed)

end

end EthLib.Consensus.DirectSafety
