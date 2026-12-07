module

public import EthLib.Consensus.Proofs.DirectSafety.LeakFloor

/-!
# The leak budget

The losses that the source envelope charges to the keys active at `x` fit budgets.

The slack, penalty and withdrawal budgets read only `x` and the window.

The leak budget also reads the slashing credit limits and the credits of the keys in the window.

The loss budget reads only `x` and the window.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Classical

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

noncomputable section

/-- The credits of the keys active at `x`, over the events of the window. -/
def referenceCredits (x : ForkedBeaconState preset) (events : List (BalanceEvent preset)) : Nat :=
  ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map fun i =>
    (events.map fun e => coverageDelta false e.before e.after i.toNat).sum).sum

/-- The credit limits of the slashing events of the window.

They bound what the whistleblower and proposer rewards of those events pay. -/
def slashingCredits (events : List (BalanceEvent preset)) : Nat :=
  (events.map fun e => if e.source = .slashings then e.creditLimit else 0).sum

/-- A running drop is at most a bound that every prefix keeps, net of its credits. -/
private theorem runningDrop_le_of_prefixes (debit credit : BalanceEvent preset → Nat)
    (events : List (BalanceEvent preset)) (bound : Nat)
    (prefixes : ∀ n, ((events.take n).map debit).sum ≤
      bound + ((events.take n).map credit).sum) :
    runningDrop debit credit events ≤ bound := by
  induction events generalizing bound with
  | nil => exact Nat.zero_le _
  | cons event rest ih =>
    -- The first event alone stays within the bound.
    have first := prefixes 1
    simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at first
    -- The rest keeps the bound net of the first event.
    have later := ih (bound + credit event - debit event) fun n => by
      have whole := prefixes (n + 1)
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons] at whole
      omega
    simp only [runningDrop]
    omega

/-- The escape credit of an event is at most the rise of the balance of the key. -/
private theorem escapeCredit_le (i : Nat) (e : BalanceEvent preset) :
    escapeCredit i e ≤ coverageDelta false e.before e.after i := by
  unfold escapeCredit slashingCredit referenceCredit
  by_cases slashed : e.source = .slashings
  · simp [slashed]
  · simp only [slashed, ↓reduceIte, Nat.add_zero]
    repeat' split
    all_goals simp [coverageDelta]

/-- The charge of a key is at most a multiple of its deficit, plus its excess and credits. -/
private theorem keyLoss_le_deficit (x : ForkedBeaconState preset) (i : Nat)
    (events : List (BalanceEvent preset)) (positive : 0 < preset.downwardBand)
    (bands : preset.IncrementWithinUpwardBand) :
    keyLoss x i events ≤
      (preset.EFFECTIVE_BALANCE_INCREMENT.toNat / preset.downwardBand + 2) *
          (effectiveAt x i + escapeDrop i events - actualBalanceAt x i) +
        (actualBalanceAt x i - effectiveAt x i) +
        (events.map fun e => coverageDelta false e.before e.after i).sum := by
  -- One increment is less than the multiple of the band above it.
  have above := Nat.lt_mul_div_succ preset.EFFECTIVE_BALANCE_INCREMENT.toNat positive
  generalize preset.EFFECTIVE_BALANCE_INCREMENT.toNat / preset.downwardBand = q at above ⊢
  unfold keyLoss
  generalize effectiveAt x i + escapeDrop i events - actualBalanceAt x i = d
  have spread : (q + 2) * d = (q + 1) * d + d := by ring
  rw [spread]
  dsimp only
  split_ifs with zero band
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · by_cases low : d ≤ preset.downwardBand
    · -- Inside the downward band, the key escaped: its rise to the peak pays the increment.
      have escaped : Escapes x i events := Classical.byContradiction fun calm => band ⟨low, calm⟩
      obtain ⟨peak, -, -, -, top, -, -⟩ := escaped
      -- The credits up to the peak are at most the credits of the key.
      have credits : ((events.take peak).map (escapeCredit i)).sum ≤
          (events.map fun e => coverageDelta false e.before e.after i).sum :=
        (((List.take_sublist peak events).map _).sum_le_sum fun _ _ => Nat.zero_le _).trans
          (List.sum_le_sum fun e _ => escapeCredit_le i e)
      omega
    · -- Below the downward band, the multiple of the deficit covers the increment.
      have grows : preset.downwardBand * (q + 1) ≤ (q + 1) * d := by
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_left _ (by omega)
      omega

/-- Two sums over lists commute. -/
private theorem sum_map_sum_comm {α β : Type} (l : List α) (m : List β) (f : α → β → Nat) :
    (l.map fun a => (m.map (f a)).sum).sum = (m.map fun b => (l.map fun a => f a b).sum).sum := by
  induction m with
  | nil => simp
  | cons b rest ih => simp only [List.map_cons, List.sum_cons, List.sum_map_add, ih]

/-- A sum over the indices active at `x` is a sum over their positions. -/
private theorem active_sum_eq (x : ForkedBeaconState preset) (indexable : x.state.RegistryIndexable)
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
private theorem active_position (x : ForkedBeaconState preset)
    (indexable : x.state.RegistryIndexable)
    {n : Nat} (member : n ∈ ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map
      UInt64.toNat).toFinset) :
    ∃ v, x.state.validators.data[n]? = some v ∧
      isActiveValidator v (getCurrentEpoch x.state) = true := by
  obtain ⟨i, inside, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
  exact (mem_getActiveValidatorIndices_of_indexable indexable).mp inside

/-- The charge of an unslashed active key: a multiple of its slack and debits, plus the rest. -/
private theorem keyLoss_le_budget {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    (supported : Apriori.Internal.Supported shared tail high)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (bands : preset.IncrementWithinUpwardBand)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    (active : isActiveValidator v (getCurrentEpoch x.state) = true) :
    keyLoss x i events ≤
      (preset.EFFECTIVE_BALANCE_INCREMENT.toNat / preset.downwardBand + 2) *
          ((effectiveAt x i - actualBalanceAt x i) +
            (events.map (Apriori.Internal.floorPenaltyDebit i)).sum +
            (events.map (Apriori.Internal.floorPartialDebit (UInt64.ofNat i))).sum +
            (events.map (slashingCredit i)).sum) +
        (actualBalanceAt x i - effectiveAt x i) +
        (events.map fun e => coverageDelta false e.before e.after i).sum := by
  have positive : 0 < preset.downwardBand := supported.2.2.2.2.2.2.2.2.2.2.2.1
  have charge := keyLoss_le_deficit x i events positive bands
  have floor := escapeDrop_le_floor shared tail supported twoSlots replayed i v found active
  -- The deficit is at most the slack and the debits.
  have deficit : effectiveAt x i + escapeDrop i events - actualBalanceAt x i ≤
      (effectiveAt x i - actualBalanceAt x i) +
        (events.map (Apriori.Internal.floorPenaltyDebit i)).sum +
        (events.map (Apriori.Internal.floorPartialDebit (UInt64.ofNat i))).sum +
        (events.map (slashingCredit i)).sum := by
    omega
  have scaled := Nat.mul_le_mul_left
    (preset.EFFECTIVE_BALANCE_INCREMENT.toNat / preset.downwardBand + 2) deficit
  omega

/-- The leak budget of a window from `x` through `high + 1`.

A factor, 6 on mainnet, multiplies the slack, penalties, withdrawal budget and slashing limits.

The excess at `x` and the credits of the keys are added once. -/
def leakBudget (x : ForkedBeaconState preset) (high : Nat)
    (events : List (BalanceEvent preset)) : Nat :=
  (preset.EFFECTIVE_BALANCE_INCREMENT.toNat / preset.downwardBand + 2) *
      (Apriori.startSlack x +
        Apriori.windowPenalties (config := config) x high (driftHorizon x high + 1) +
        Apriori.withdrawalBudget (config := config) x high + slashingCredits events) +
    initialExcess x + referenceCredits x events

/-- The charge of an active key: a multiple of its slack and debits, plus its debits.

An escape inside the downward band pays its increment from the debits. -/
private theorem keyLoss_le_debits {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    (supported : Apriori.Internal.Supported shared tail high)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (bands : preset.IncrementWithinUpwardBand)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    (active : isActiveValidator v (getCurrentEpoch x.state) = true) :
    keyLoss x i events ≤
      (preset.EFFECTIVE_BALANCE_INCREMENT.toNat / preset.downwardBand + 2) *
          ((effectiveAt x i - actualBalanceAt x i) +
            (events.map (Apriori.Internal.floorPenaltyDebit i)).sum +
            (events.map (Apriori.Internal.floorPartialDebit (UInt64.ofNat i))).sum) +
        ((events.map (Apriori.Internal.floorPenaltyDebit i)).sum +
          (events.map (Apriori.Internal.floorPartialDebit (UInt64.ofNat i))).sum) := by
  have positive : 0 < preset.downwardBand := supported.2.2.2.2.2.2.2.2.2.2.2.1
  have floor := escapeDrop_le_floor shared tail supported twoSlots replayed i v found active
  have paid := increment_lt_debits_of_escapes shared tail supported twoSlots bands replayed i v
    found active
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

/-- The penalty debit of a key that is unslashed at `x`, and zero for any other key. -/
private def unslashedPenaltyDebit (x : ForkedBeaconState preset) (n : Nat) :
    BalanceEvent preset → Nat := fun e =>
  if (x.state.validators.data[n]?.map (·.slashed)).getD true then 0
    else Apriori.Internal.floorPenaltyDebit n e

/-- For a key unslashed at `x`, it is the penalty debit. -/
private theorem unslashedPenaltyDebit_eq {x : ForkedBeaconState preset} {n : Nat} {v : Validator}
    (found : x.state.validators.data[n]? = some v) (unslashed : v.slashed = false) :
    unslashedPenaltyDebit x n = Apriori.Internal.floorPenaltyDebit n := by
  funext e
  simp [unslashedPenaltyDebit, found, unslashed]

/-- On a supported branch, the penalties of the unslashed keys active at `x` fit the window. -/
private theorem active_penalties_le {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    (supported : Apriori.Internal.Supported shared tail high)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map fun i =>
      (events.map (unslashedPenaltyDebit x i.toNat)).sum).sum ≤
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
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    (supported : Apriori.Internal.Supported shared tail high)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map fun i =>
      (events.map (Apriori.Internal.floorPartialDebit (UInt64.ofNat i.toNat))).sum).sum ≤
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
    have unit := Apriori.Internal.ceiling_unit_of_guard shared genesis aligned electra
      guard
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

/-- On a supported branch, the losses charged to the unslashed keys active at `x` fit the budget. -/
theorem lossCorrection_le_leakBudget {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    (supported : Apriori.Internal.Supported shared tail high)
    -- An epoch has at least two slots, so no epoch of the window reaches the far future.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The preset keeps one increment within the upward band of hysteresis.
    (bands : preset.IncrementWithinUpwardBand)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    lossCorrection x events ≤ leakBudget (config := config) x high events := by
  obtain ⟨genesis, -, -, -, early, endEpoch, -⟩ := id supported
  have xIndexable := (run_justified_separated shared genesis).1.registryIndexable
  -- The per-key budgets, in the form of the producers.
  let unslashed := unslashedPenaltyDebit x
  let paid : Nat → Nat := fun n =>
    (events.map (Apriori.Internal.floorPartialDebit (UInt64.ofNat n))).sum
  let credited : Nat → Nat := fun n => (events.map (slashingCredit n)).sum
  have each : ∀ i ∈ getActiveValidatorIndices x.state (getCurrentEpoch x.state),
      (match x.state.validators.data[i.toNat]? with
        | none => 0
        | some v => if v.slashed then 0 else keyLoss x i.toNat events) ≤
      (preset.EFFECTIVE_BALANCE_INCREMENT.toNat / preset.downwardBand + 2) *
          ((effectiveAt x i.toNat - actualBalanceAt x i.toNat) +
            (events.map (unslashed i.toNat)).sum + paid i.toNat + credited i.toNat) +
        (actualBalanceAt x i.toNat - effectiveAt x i.toNat) +
        (events.map fun e => coverageDelta false e.before e.after i.toNat).sum := by
    intro i member
    obtain ⟨v, found, active⟩ :=
      (mem_getActiveValidatorIndices_of_indexable xIndexable).mp member
    cases slashed : v.slashed
    · have bound := keyLoss_le_budget shared tail supported twoSlots bands replayed i.toNat v found
        active
      rw [show unslashed i.toNat = _ from unslashedPenaltyDebit_eq found slashed]
      simpa only [paid, credited, found, slashed, Option.map_some,
        Option.getD_some,
        Bool.false_eq_true, ↓reduceIte] using bound
    · simp only [found, slashed, ↓reduceIte]
      exact Nat.zero_le _
  have penalties := active_penalties_le shared tail supported twoSlots replayed
  have partials := active_partials_le shared tail supported twoSlots replayed
  -- The slashing credits of the keys fit the credit limits of the slashing events.
  have slashings : ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map fun i =>
      credited i.toNat).sum ≤ slashingCredits events := by
    rw [sum_map_sum_comm _ events fun (i : ValidatorIndex) => slashingCredit i.toNat]
    obtain ⟨found, foundOk, bounded⟩ := shared.balanceEvents_bounded tail genesis early high
    cases Except.ok.inj (foundOk.symm.trans replayed)
    unfold slashingCredits
    refine List.sum_le_sum fun e member => ?_
    rw [active_sum_eq x xIndexable fun n => slashingCredit n e]
    by_cases source : e.source = .slashings
    · -- The positions of the active indices lie inside the registry.
      have inside : ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map
          UInt64.toNat).toFinset ⊆ Finset.range x.state.validators.data.size := by
        intro n member
        obtain ⟨v, found, _⟩ := active_position x xIndexable member
        exact Finset.mem_range.mpr (Array.getElem?_eq_some_iff.mp found).1
      have total := coverage_event_sum e x.state.validators.data.size false
      simp only [slashingCredit, source, ↓reduceIte, Bool.false_eq_true] at total ⊢
      exact ((Finset.sum_le_sum_of_subset inside).trans total).trans (bounded e member).1
    · simp [slashingCredit, source]
  -- Sum the charges of the keys and split the sum by budget.
  unfold lossCorrection
  refine (List.sum_le_sum each).trans ?_
  simp only [List.sum_map_add, List.sum_map_mul_left]
  unfold leakBudget Apriori.startSlack initialExcess referenceCredits
  gcongr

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

/-- Under the guard through `high + 2`, the losses read up to `high` fit the budget there. -/
theorem lossCorrection_le_leakBudget_of_guard {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    (genesis : Genesis (config := config) (checks := checks) g) (parameters : Parameters preset)
    (caps : CapOrder preset) (aligned : MaxEffectiveBalancesAligned preset)
    -- The run ends before Gloas and starts by epoch `high + 1`.
    (early : y.fork < .glamsterdam)
    (startEpoch : (getCurrentEpoch x.state).toNat ≤ high + 1)
    -- The guard of the window, one epoch longer than the events read.
    (guard : Apriori.aprioriGuardAt config x (high + 1))
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (bands : preset.IncrementWithinUpwardBand)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    lossCorrection x events ≤ leakBudget (config := config) x (high + 1) events := by
  -- Cut the run after its last step that starts by epoch `high + 1`.
  obtain ⟨m, pre, forkLe, endEpoch, same⟩ := tail.exists_cut_balanceEvents high startEpoch
  exact lossCorrection_le_leakBudget shared pre
    ⟨genesis, parameters, caps, aligned, Nat.lt_of_le_of_lt forkLe early, endEpoch, guard⟩
    twoSlots bands (same.trans replayed)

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

/-- On a supported branch, the losses charged to the unslashed keys active at `x` fit the budget.

The budget reads only `x` and the window. -/
theorem lossCorrection_le_lossBudget {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    (supported : Apriori.Internal.Supported shared tail high)
    -- An epoch has at least two slots, so no epoch of the window reaches the far future.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The preset keeps one increment within the upward band of hysteresis.
    (bands : preset.IncrementWithinUpwardBand)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    lossCorrection x events ≤ lossBudget (config := config) x high := by
  obtain ⟨genesis, -, -, -, -, -, -⟩ := id supported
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
  have penalties := active_penalties_le shared tail supported twoSlots replayed
  have partials := active_partials_le shared tail supported twoSlots replayed
  -- Sum the charges of the keys and split the sum by budget.
  unfold lossCorrection
  refine (List.sum_le_sum each).trans ?_
  simp only [List.sum_map_add, List.sum_map_mul_left]
  unfold lossBudget Apriori.startSlack
  gcongr

/-- Under the guard through `high + 2`, the losses read up to `high` fit the budget there. -/
theorem lossCorrection_le_lossBudget_of_guard {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    (genesis : Genesis (config := config) (checks := checks) g) (parameters : Parameters preset)
    (caps : CapOrder preset) (aligned : MaxEffectiveBalancesAligned preset)
    -- The run ends before Gloas and starts by epoch `high + 1`.
    (early : y.fork < .glamsterdam)
    (startEpoch : (getCurrentEpoch x.state).toNat ≤ high + 1)
    -- The guard of the window, one epoch longer than the events read.
    (guard : Apriori.aprioriGuardAt config x (high + 1))
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (bands : preset.IncrementWithinUpwardBand)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    lossCorrection x events ≤ lossBudget (config := config) x (high + 1) := by
  -- Cut the run after its last step that starts by epoch `high + 1`.
  obtain ⟨m, pre, forkLe, endEpoch, same⟩ := tail.exists_cut_balanceEvents high startEpoch
  exact lossCorrection_le_lossBudget shared pre
    ⟨genesis, parameters, caps, aligned, Nat.lt_of_le_of_lt forkLe early, endEpoch, guard⟩
    twoSlots bands (same.trans replayed)

end

end EthLib.Consensus.DirectSafety
