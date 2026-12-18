module

public import EthLib.Consensus.Proofs.DirectSafety.Apriori.Penalties

/-!
# The stake ceiling of a guarded window

The first a priori ceiling of a guarded window holds one increment, before and from Electra.

The ceiling and the floor of a supported branch hold at every fork before Gloas.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Apriori Apriori.Internal

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Under the guard, the first ceiling of the window holds one increment, at every fork.

It assumes that no two keys of the run derive one legacy key at the upgrade to PQ.

Such a pair would be a collision of SHAKE256 at 40 bytes. -/
theorem increment_le_ceiling_of_guard {g x : ForkedBeaconState preset} {high : Nat}
    (shared : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset) (aligned : MaxEffectiveBalancesAligned preset)
    (guard : aprioriGuardAt config x high) (keys : ¬ LegacyKeyCollision shared.legacyKeys) :
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ stakeCeilingAt config x high 0 := by
  by_cases electra : .pectra ≤ x.fork
  · exact ceiling_unit_of_guardWith shared genesis keys aligned electra guard
  -- Before Electra, the window has an epoch before the fork.
  have before : x.fork < .pectra := Nat.lt_of_not_le electra
  have positive : 0 < preElectraEpochs config x high := by
    unfold preElectraEpochs
    simp only [before, ↓reduceIte]
    split_ifs <;> omega
  -- The first ceiling is the activation balance times the active and scheduled keys.
  have first : stakeCeilingAt config x high 0 = preset.MIN_ACTIVATION_BALANCE.toNat *
      (referenceCount x + scheduledActivationCount x) := by
    simp [stakeCeilingAt, stakeCeilingAtWith, stakeCeilingWith, positive]
  -- Each active key holds at most the cap, which is at most the activation balance.
  have reference := refStake_le_cap_count shared genesis caps before
  have cap := Nat.mul_le_mul_right (referenceCount x)
    (UInt64.le_iff_toNat_le.mp caps.activation)
  have scheduled := Nat.mul_le_mul_left preset.MIN_ACTIVATION_BALANCE.toNat
    (Nat.le_add_right (referenceCount x) (scheduledActivationCount x))
  rw [first]
  exact (increment_le_referenceWith shared genesis keys aligned guard).trans
    (reference.trans (cap.trans scheduled))

/-- The previous-only stake at `x` is the sum over the registry positions of `x`. -/
private theorem previousOnlyStake_eq_range (x : ForkedBeaconState preset) :
    previousOnlyStake x = ∑ n ∈ Finset.range x.state.validators.data.size,
      ((x.state.validators.data[n]?).map fun v =>
        if isActiveValidator v (getPreviousEpoch x.state) &&
            !isActiveValidator v (getCurrentEpoch x.state) then
          v.effectiveBalance.toNat else 0).getD 0 := by
  unfold previousOnlyStake
  rw [Finset.sum_range, ← List.sum_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

/-- Positions of `x` active only at its previous epoch fit its previous-only stake. -/
private theorem sum_le_previousOnlyStake (x : ForkedBeaconState preset) (T : Finset Nat)
    (each : ∀ n ∈ T, ∃ w, x.state.validators.data[n]? = some w ∧
      isActiveValidator w (getPreviousEpoch x.state) = true ∧
        isActiveValidator w (getCurrentEpoch x.state) = false) :
    (∑ n ∈ T, effectiveAt x n) ≤ previousOnlyStake x := by
  rw [previousOnlyStake_eq_range]
  refine (Finset.sum_congr rfl fun n member => ?_).trans_le (Finset.sum_le_sum_of_subset ?_)
  · obtain ⟨w, found, previous, current⟩ := each n member
    simp [effectiveAt, found, previous, current]
  · intro n member
    obtain ⟨w, found, -⟩ := each n member
    exact Finset.mem_range.mpr (Array.getElem?_eq_some_iff.mp found).1

/-- Before Electra, the stake active at the previous epoch of `y` fits the ceiling at `y`.

The bound adds the stake at `x` of the keys active at the previous epoch of `x` and not at `x`.

Those keys exit at the epoch of `x`, so they count only when `y` is in that epoch. -/
theorem pre_previous_ceiling {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y) (high : Nat)
    (supported : Supported shared tail high) (early : y.fork < .pectra) :
    (∑ i ∈ (getActiveValidatorIndices y.state (getPreviousEpoch y.state)).toFinset,
      effectiveAt y i.toNat) ≤ stakeCeilingAt config x high (ix x y) + previousOnlyStake x := by
  have genesis := supported.1
  have yIndexable := (run_justified_separated (shared.append tail) genesis).1.registryIndexable
  have endpoint := supported.2.2.2.2.2.1
  have life := tail.registryLifecycle (.inl (Nat.lt_trans early (by decide)))
  have later := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  -- The keys not yet activated at `x`, or not yet exited at `x`.
  let W : UInt64 → Bool := fun i => (x.state.validators.data[i.toNat]?).all fun w =>
    w.activationEpoch == FAR_FUTURE_EPOCH || decide (getCurrentEpoch x.state < w.exitEpoch)
  -- A key active at the previous epoch of `y` that had exited at `x` is previous-only at `x`.
  have key : ∀ i ∈ (getActiveValidatorIndices y.state (getPreviousEpoch y.state)).toFinset,
      W i ≠ true → ∃ w, x.state.validators.data[i.toNat]? = some w ∧
        isActiveValidator w (getPreviousEpoch x.state) = true ∧
        isActiveValidator w (getCurrentEpoch x.state) = false ∧
        getCurrentEpoch y.state = getCurrentEpoch x.state := by
    intro i inside notW
    obtain ⟨v, found, active⟩ := (mem_getActiveValidatorIndices_of_indexable yIndexable).mp
      (List.mem_toFinset.mp inside)
    cases old : x.state.validators.data[i.toNat]? with
    | none => simp [W, old] at notW
    | some w =>
      obtain ⟨v', found', kept⟩ := life.validators _ w old
      obtain rfl : v' = v := Option.some.inj (found'.symm.trans found)
      simp only [W, old, Option.all_some] at notW
      rw [Ne, Bool.not_eq_true, Bool.or_eq_false_iff, beq_eq_false_iff_ne,
        decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt] at notW
      have activation := kept.activationEpoch notW.1
      have previousY := Uint64.toNat_saturatingSub (getCurrentEpoch y.state) 1
      have previousX := Uint64.toNat_saturatingSub (getCurrentEpoch x.state) 1
      unfold getPreviousEpoch at active ⊢
      simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, Bool.and_eq_false_iff,
        UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at active ⊢
      rw [activation] at active
      have one : UInt64.toNat 1 = 1 := rfl
      have xBound := (getCurrentEpoch x.state).toNat_lt
      have yBound := (getCurrentEpoch y.state).toNat_lt
      have exitBound := v'.exitEpoch.toNat_lt
      -- The exit epoch at `y` is the one at `x`, or both it and the epoch of `x` are the last.
      have exit : v'.exitEpoch.toNat = w.exitEpoch.toNat ∨
          w.exitEpoch.toNat = 2 ^ 64 - 1 ∧ (getCurrentEpoch x.state).toNat = 2 ^ 64 - 1 := by
        by_cases assigned : w.exitEpoch = FAR_FUTURE_EPOCH
        · rw [assigned, far] at notW ⊢
          omega
        · exact Or.inl (congrArg UInt64.toNat (kept.exitEpoch assigned))
      refine ⟨w, rfl, ⟨?_, ?_⟩, Or.inr (decide_eq_false notW.2), UInt64.toNat_inj.mp ?_⟩
      all_goals omega
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun i => W i = true)]
  refine Nat.add_le_add ?_ ?_
  · -- The keys not exited at `x` are window activations, each capped.
    have count : ((getActiveValidatorIndices y.state (getPreviousEpoch y.state)).toFinset.filter
        fun i => W i = true).card ≤
        activeCountPath config (referenceCount x + scheduledActivationCount x) (ix x y) := by
      refine le_trans ?_ (windowActivations_le_countPath shared genesis tail early)
      rw [← Finset.card_image_of_injective _ (fun a b same => UInt64.toNat_inj.mp same)]
      refine Finset.card_le_card fun n member => ?_
      obtain ⟨i, chosen, rfl⟩ := Finset.mem_image.mp member
      obtain ⟨inside, keep⟩ := Finset.mem_filter.mp chosen
      obtain ⟨v, found, active⟩ := (mem_getActiveValidatorIndices_of_indexable yIndexable).mp
        (List.mem_toFinset.mp inside)
      simp only [Finset.mem_filter, Finset.mem_range, found, Option.any_some, bne_iff_ne, ne_eq,
        Bool.and_eq_true]
      exact ⟨(Array.getElem?_eq_some_iff.mp found).1,
        Consensus.Internal.assigned_of_active active, keep⟩
    calc _ ≤ ∑ i ∈ (getActiveValidatorIndices y.state (getPreviousEpoch y.state)).toFinset.filter
          (fun i => W i = true), preset.MAX_EFFECTIVE_BALANCE.toNat := by
            apply Finset.sum_le_sum
            intro i member
            obtain ⟨v, found, _⟩ := (mem_getActiveValidatorIndices_of_indexable yIndexable).mp
              (List.mem_toFinset.mp (Finset.mem_filter.mp member).1)
            simpa [effectiveAt, found] using
              pre_validator_cap shared tail high supported early v (Array.mem_of_getElem? found)
         _ ≤ _ := by
            rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
            exact pre_meb_count_le_ceiling shared tail high supported early
              (by unfold ix driftHorizon; omega) count
  · -- The other keys are previous-only at `x`, with no larger effective balance at `y`.
    let rest := (getActiveValidatorIndices y.state (getPreviousEpoch y.state)).toFinset.filter
      fun i => ¬ W i = true
    refine le_trans ?_ (sum_le_previousOnlyStake x (rest.image UInt64.toNat) ?_)
    · rw [Finset.sum_image fun a _ b _ same => UInt64.toNat_inj.mp same]
      refine Finset.sum_le_sum fun i member => ?_
      obtain ⟨inside, notW⟩ := Finset.mem_filter.mp member
      obtain ⟨w, old, -, -, same⟩ := key i inside notW
      exact tail.effectiveAt_le_of_same_epoch same _ (Array.getElem?_eq_some_iff.mp old).1
    · intro n member
      obtain ⟨i, chosen, rfl⟩ := Finset.mem_image.mp member
      obtain ⟨inside, notW⟩ := Finset.mem_filter.mp chosen
      obtain ⟨w, old, previous, current, -⟩ := key i inside notW
      exact ⟨w, old, previous, current⟩

/-- The ceiling and the floor of a supported branch at every fork before Gloas. -/
theorem ceilingFloor
    -- A shared run from `g` to `x`, then a branch from `x` to `y`, read through `high`.
    {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y) (high : Nat)
    -- The branch is supported, with an end before Gloas by `high + 1` among its conditions.
    (supported : Supported shared tail high)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) :
    -- The stake active at the current epoch of `y` fits the ceiling at the epochs since `x`.
    (∑ i ∈ (getActiveValidatorIndices y.state (getCurrentEpoch y.state)).toFinset,
      effectiveAt y i.toNat) ≤ stakeCeilingAt config x high (ix x y) ∧
    -- The stake active at its previous epoch fits it too, with the previous-only stake at `x`.
    (∑ i ∈ (getActiveValidatorIndices y.state (getPreviousEpoch y.state)).toFinset,
      effectiveAt y i.toNat) ≤ stakeCeilingAt config x high (ix x y) + previousOnlyStake x ∧
    -- The total active balance of `y`, when it is computed, is at least the floor.
    ∀ total, getTotalActiveBalance y.state = .ok total →
      stakeFloorAt config x high (ix x y) ≤ total.toNat := by
  rcases regime_of_supported shared tail supported with electra | before
  · -- From Electra the previous-epoch sum fits the ceiling alone.
    obtain ⟨current, previous, floor⟩ :=
      ceilingFloor_electra shared tail high supported twoSlots electra
    exact ⟨current, previous.trans (Nat.le_add_right _ _), floor⟩
  · -- Before Electra the guard keeps the whole branch before Electra.
    obtain ⟨genesis, parameters, caps, aligned, -, endEpoch, guard⟩ := id supported
    exact ⟨pre_current_ceiling shared tail high supported before,
      pre_previous_ceiling shared tail high supported before,
      pre_floor_all_runs shared genesis parameters caps aligned guard twoSlots tail before
        endEpoch⟩

end EthLib.Consensus.DirectSafety
