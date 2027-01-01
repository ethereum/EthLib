module

public import EthLib.Consensus.Proofs.DirectSafety.Cohorts
public import EthLib.Consensus.Proofs.DirectSafety.Safety
import EthLib.Consensus.Proofs.Transition.ActiveKept

/-!
# The count path before Electra

The active validators of a branch before Electra follow a path that reads only its start.

The start is the active and scheduled validators of the first state of the branch.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

noncomputable section

namespace Apriori

/-- The active-count path before the fork: `A_0` is given, and `A_(t+1) = A_t + c A_t`.

Here `c` is the validator churn limit of Phase 0, a count of validators per epoch.

It is the active count over the churn quotient, and at least the minimum churn of Phase 0.

The path is a derived bound on the active count, not a rule of the specification. -/
def activeCountPath (config : Config) (start : Nat) : Nat → Nat
  | 0 => start
  | t + 1 => activeCountPath config start t + cohortCap config (activeCountPath config start t)

/-- `N`: the number of active keys at `x`. -/
noncomputable def referenceCount (x : ForkedBeaconState preset) : Nat :=
  (activeKeys x.state).card

/-- `Sx`: the number of validators whose activation epoch is set and after `x`. -/
def scheduledActivationCount (x : ForkedBeaconState preset) : Nat :=
  x.state.validators.data.toList.countP fun v =>
    decide (getCurrentEpoch x.state < v.activationEpoch) && v.activationEpoch != FAR_FUTURE_EPOCH

namespace Internal

open Uint64

/-- The count path grows with the number of epochs. -/
theorem countPath_monotone (config : Config) (start : Nat) :
    Monotone (activeCountPath config start) :=
  monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _

/-- The count path from a larger start stays larger. -/
theorem countPath_start_mono (config : Config) {a b : Nat} (le : a ≤ b) (t : Nat) :
    activeCountPath config a t ≤ activeCountPath config b t := by
  induction t with
  | zero => exact le
  | succ t ih =>
    exact Nat.add_le_add ih (max_le_max_left _ (Nat.div_le_div_right ih))

/-- The active keys at `x` are at most the active validators at `x`. -/
theorem referenceCount_le_activeCount (x : ForkedBeaconState preset) :
    referenceCount x ≤ activeCount x.state := by
  classical
  unfold referenceCount activeKeys keysAt activeCount
  exact (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)

/-- The active validators at `x` are at most its active keys, since registry keys are distinct. -/
theorem activeCount_le_refCount {g x : ForkedBeaconState preset}
    (shared : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g) :
    activeCount x.state ≤ referenceCount x := by
  have indexable := (run_justified_separated shared genesis).1.registryIndexable
  have inside : ∀ i ∈ getActiveValidatorIndices x.state (getCurrentEpoch x.state),
      i.toNat < x.state.validators.data.size := fun i member => by
    obtain ⟨v, found, _⟩ := (mem_getActiveValidatorIndices_of_indexable indexable).mp member
    exact (Array.getElem?_eq_some_iff.mp found).1
  have nodup : (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).Nodup :=
    (getActiveValidatorIndices_sorted_of_indexable indexable _).imp
      fun {a b} less (same : a = b) => by
      subst same; exact UInt64.lt_irrefl _ less
  rw [activeCount, referenceCount, activeKeys, Finset.card_eq_sum_ones,
    keys_sum x.state _ (shared.pubkeysDistinct genesis) inside fun _ => 1,
    ← List.toFinset_card_of_nodup nodup, Finset.card_eq_sum_ones]
  exact (Finset.sum_congr rfl fun i member => by
    simp [Array.getElem?_eq_getElem (inside i (List.mem_toFinset.mp member))]).ge

/-- Before Electra, the validators given an activation epoch in the window follow `A_t`. -/
theorem windowActivations_le_countPath {g x z : ForkedBeaconState preset}
    -- A run leads from `g` to `x`.
    (shared : Run config checks g x)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- A second run goes on from `x` to `z`, and the fork of `z` is before Electra.
    (tail : Run config checks x z) (early : z.fork < .pectra) :
    -- The validators given an activation epoch are counted at the end `z` of the run from `x`.
    ((Finset.range z.state.validators.data.size).filter fun i =>
      (z.state.validators.data[i]?).any (·.activationEpoch != FAR_FUTURE_EPOCH) &&
        -- Those already exited at `x` are left out.
        (x.state.validators.data[i]?).all fun w => w.activationEpoch == FAR_FUTURE_EPOCH ||
          decide (getCurrentEpoch x.state < w.exitEpoch)).card ≤
      -- `A_t` is the count path from the active and scheduled validators at `x`.
      activeCountPath config (referenceCount x + scheduledActivationCount x)
        -- Here `t` is the number of epochs from `x` to `z`.
        ((getCurrentEpoch z.state).toNat - (getCurrentEpoch x.state).toNat) :=
  windowActivations_le tail early _
    (Nat.add_le_add_right (activeCount_le_refCount shared genesis) _) fun _ => Nat.le_refl _

/-- Before Electra, the active validators at each state of a branch from `x` follow `A_t`.

Each of them is given an activation epoch, and it had not exited at `x`.

So it is one of the validators given an activation epoch in the window.

Their count follows `A_t`. -/
theorem activeCount_le_countPath {g x z : ForkedBeaconState preset}
    (shared : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (tail : Run config checks x z) (early : z.fork < .pectra) :
    activeCount z.state ≤ activeCountPath config (referenceCount x + scheduledActivationCount x)
      ((getCurrentEpoch z.state).toNat - (getCurrentEpoch x.state).toNat) := by
  have within := z.state.validators.size_le (Nat.lt_trans early (by decide))
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have later := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
  have life := tail.registryLifecycle
  refine Nat.le_trans ?_ (windowActivations_le_countPath shared genesis tail early)
  have nodup : (getActiveValidatorIndices z.state (getCurrentEpoch z.state)).Nodup :=
    (getActiveValidatorIndices_sorted within _).imp fun {a b} less (same : a = b) => by
      subst same; exact UInt64.lt_irrefl _ less
  rw [activeCount, ← List.toFinset_card_of_nodup nodup,
    ← Finset.card_image_of_injective _ (fun a b same => UInt64.toNat_inj.mp same)]
  refine Finset.card_le_card fun i member => ?_
  obtain ⟨j, chosen, rfl⟩ := Finset.mem_image.mp member
  obtain ⟨v, found, active⟩ := (mem_getActiveValidatorIndices within).mp
    (List.mem_toFinset.mp chosen)
  have activated := Consensus.Internal.assigned_of_active active
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq,
    UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at active
  have exitBound := v.exitEpoch.toNat_lt
  simp only [Finset.mem_filter, Finset.mem_range, found, Option.any_some, bne_iff_ne, ne_eq,
    Bool.and_eq_true]
  refine ⟨(Array.getElem?_eq_some_iff.mp found).1, activated, ?_⟩
  -- A validator that had exited at `x` keeps its exit epoch, so it is not active at `z`.
  cases old : x.state.validators.data[j.toNat]? with
  | none => rfl
  | some w =>
    obtain ⟨v', found', kept⟩ := life.validators _ w old
    obtain rfl : v' = v := Option.some.inj (found'.symm.trans found)
    simp only [Option.all_some, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    by_cases assigned : w.exitEpoch = FAR_FUTURE_EPOCH
    · right
      rw [UInt64.lt_iff_toNat_lt, assigned, far]
      omega
    · right
      have same := kept.exitEpoch assigned
      rw [UInt64.lt_iff_toNat_lt, ← same]
      omega

/-- One step of the shifted count path grows by at most `(q + 1) / q`. -/
private theorem activeCountPath_step_scaled (config : Config) (start t : Nat) :
    -- Scale the shifted next step by `q`.
    config.CHURN_LIMIT_QUOTIENT.toNat *
        (activeCountPath config start (t + 1) +
          config.MIN_PER_EPOCH_CHURN_LIMIT.toNat *
            config.CHURN_LIMIT_QUOTIENT.toNat) ≤
      -- Bound it by the shifted current step scaled by `q + 1`.
      (config.CHURN_LIMIT_QUOTIENT.toNat + 1) *
        (activeCountPath config start t +
          config.MIN_PER_EPOCH_CHURN_LIMIT.toNat *
            config.CHURN_LIMIT_QUOTIENT.toNat) := by
  set q := config.CHURN_LIMIT_QUOTIENT.toNat
  set m := config.MIN_PER_EPOCH_CHURN_LIMIT.toNat
  set a := activeCountPath config start t
  have step : activeCountPath config start (t + 1) = a + max m (a / q) := rfl
  rw [step]
  have branch : q * max m (a / q) ≤ a + m * q := by
    rcases le_total m (a / q) with h | h
    · rw [max_eq_right h]
      have := Nat.mul_div_le a q
      omega
    · rw [max_eq_left h]
      have : q * m = m * q := Nat.mul_comm q m
      omega
  have expand : q * (a + max m (a / q) + m * q) =
      q * a + q * max m (a / q) + q * (m * q) := by
    rw [Nat.mul_add, Nat.mul_add]
  have expand' : (q + 1) * (a + m * q) = q * a + a + q * (m * q) + m * q := by
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul]
    omega
  rw [expand, expand']
  omega

/-- The shifted count path grows by at most the factor `(q + 1) / q` per epoch. -/
theorem activeCountPath_scaled_le (config : Config) (start t : Nat) :
    -- Scale the shifted path at epoch `t` by `q ^ t`.
    config.CHURN_LIMIT_QUOTIENT.toNat ^ t *
        (activeCountPath config start t +
          config.MIN_PER_EPOCH_CHURN_LIMIT.toNat *
            config.CHURN_LIMIT_QUOTIENT.toNat) ≤
      -- Bound it by the shifted start scaled by `(q + 1) ^ t`.
      (config.CHURN_LIMIT_QUOTIENT.toNat + 1) ^ t *
        (start + config.MIN_PER_EPOCH_CHURN_LIMIT.toNat *
          config.CHURN_LIMIT_QUOTIENT.toNat) := by
  induction t with
  | zero => simp [activeCountPath]
  | succ t ih =>
    have step := activeCountPath_step_scaled config start t
    have scaled := Nat.mul_le_mul_left (config.CHURN_LIMIT_QUOTIENT.toNat ^ t) step
    have combined :
        config.CHURN_LIMIT_QUOTIENT.toNat ^ (t + 1) *
            (activeCountPath config start (t + 1) +
              config.MIN_PER_EPOCH_CHURN_LIMIT.toNat *
                config.CHURN_LIMIT_QUOTIENT.toNat) ≤
          (config.CHURN_LIMIT_QUOTIENT.toNat + 1) *
            (config.CHURN_LIMIT_QUOTIENT.toNat ^ t *
              (activeCountPath config start t +
                config.MIN_PER_EPOCH_CHURN_LIMIT.toNat *
                  config.CHURN_LIMIT_QUOTIENT.toNat)) := by
      rw [pow_succ, Nat.mul_assoc]
      calc config.CHURN_LIMIT_QUOTIENT.toNat ^ t *
              (config.CHURN_LIMIT_QUOTIENT.toNat *
                (activeCountPath config start (t + 1) +
                  config.MIN_PER_EPOCH_CHURN_LIMIT.toNat *
                    config.CHURN_LIMIT_QUOTIENT.toNat))
          ≤ config.CHURN_LIMIT_QUOTIENT.toNat ^ t *
              ((config.CHURN_LIMIT_QUOTIENT.toNat + 1) *
                (activeCountPath config start t +
                  config.MIN_PER_EPOCH_CHURN_LIMIT.toNat *
                    config.CHURN_LIMIT_QUOTIENT.toNat)) := scaled
        _ = (config.CHURN_LIMIT_QUOTIENT.toNat + 1) *
              (config.CHURN_LIMIT_QUOTIENT.toNat ^ t *
                (activeCountPath config start t +
                  config.MIN_PER_EPOCH_CHURN_LIMIT.toNat *
                    config.CHURN_LIMIT_QUOTIENT.toNat)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (config.CHURN_LIMIT_QUOTIENT.toNat ^ t)
              (config.CHURN_LIMIT_QUOTIENT.toNat + 1), Nat.mul_assoc]
    refine combined.trans ?_
    rw [pow_succ', Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ih

/-- The count path grows by at most the final count churn at each epoch. -/
theorem countPath_growth_le (config : Config) (start horizon : Nat) :
    activeCountPath config start horizon ≤
      start + horizon * cohortCap config (activeCountPath config start horizon) := by
  have mono : Monotone (activeCountPath config start) :=
    countPath_monotone _ _
  induction horizon with
  | zero => simp [activeCountPath]
  | succ horizon ih =>
    have churn : cohortCap config (activeCountPath config start horizon) ≤
        cohortCap config (activeCountPath config start (horizon + 1)) :=
      max_le_max_left _ (Nat.div_le_div_right (mono (Nat.le_succ horizon)))
    calc
      activeCountPath config start (horizon + 1) =
          activeCountPath config start horizon +
            cohortCap config (activeCountPath config start horizon) := rfl
      _ ≤ start + horizon * cohortCap config (activeCountPath config start (horizon + 1)) +
          cohortCap config (activeCountPath config start (horizon + 1)) :=
        Nat.add_le_add (ih.trans (Nat.add_le_add_left (Nat.mul_le_mul_left horizon churn) _))
          churn
      _ = _ := by rw [Nat.succ_mul]; omega

/-- The pre-fork count path pays its growth using the churn at the window endpoint. -/
theorem countPath_growth_window (config : Config) (start elapsed horizon : Nat)
    (within : elapsed ≤ horizon) :
    activeCountPath config start elapsed - start ≤
      horizon * cohortCap config (activeCountPath config start horizon) := by
  have mono : Monotone (activeCountPath config start) :=
    countPath_monotone _ _
  have bound := (mono within).trans (countPath_growth_le config start horizon)
  omega

/-- Before Electra, the keys active at `x` or recent at the end of a branch follow `A_t`. -/
theorem active_recent_window_keys {g x y : ForkedBeaconState preset}
    -- A run leads from `g` to `x`.
    (shared : Run config checks g x)
    -- A second run goes on from `x` to `y`.
    (tail : Run config checks x y)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The fork of `y` is before Electra.
    (early : y.fork < .pectra) :
    -- Count the keys active at `x` and the keys recent at `y`.
    (activeKeys x.state ∪ (recentKeys y.state \
      -- The keys active only at the previous epoch of `x` are left out.
      (keysAt x.state (getActiveValidatorIndices x.state (getPreviousEpoch x.state)) \
        activeKeys x.state))).card ≤
      -- The count is at most `A_t`, the count path from the active and scheduled validators at `x`.
      activeCountPath config (referenceCount x + scheduledActivationCount x)
        -- Here `t` is the number of epochs from `x` to `y`.
        ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) := by
  classical
  let indices := (Finset.range y.state.validators.data.size).filter fun i =>
    (y.state.validators.data[i]?).any (·.activationEpoch != FAR_FUTURE_EPOCH) &&
      (x.state.validators.data[i]?).all fun w => w.activationEpoch == FAR_FUTURE_EPOCH ||
        decide (getCurrentEpoch x.state < w.exitEpoch)
  let key := keyAt y.state
  have xEarly : x.fork < .glamsterdam := Nat.lt_of_le_of_lt
    (fork_le_of_chainSteps tail.chainSteps) (Nat.lt_trans early (by decide))
  have finiteX := getCurrentEpoch_ne_farFuture twoSlots x.state
  have finiteBelow {epoch current : Epoch} (finite : current ≠ FAR_FUTURE_EPOCH)
      (lower : epoch ≤ current) : epoch ≠ FAR_FUTURE_EPOCH := by
    intro far
    have bound := UInt64.le_iff_toNat_le.mp lower
    have maximum := current.toNat_lt
    have different := mt UInt64.toNat_inj.mp finite
    rw [far] at bound
    change 18446744073709551615 ≤ _ at bound
    change current.toNat ≠ 18446744073709551615 at different
    omega
  have later := currentEpoch_le_of_chainSteps tail.chainSteps
  have life := tail.registryLifecycle
  have subset : activeKeys x.state ∪ (recentKeys y.state \
      (keysAt x.state (getActiveValidatorIndices x.state (getPreviousEpoch x.state)) \
        activeKeys x.state)) ⊆ indices.image key := by
    intro k member
    rcases Finset.mem_union.mp member with active | recent
    · obtain ⟨i, v, before, same, active⟩ := (mem_keysAt_epoch xEarly _ k).mp active
      obtain ⟨w, after, kept⟩ := life.validators i v before
      obtain ⟨z, zFound, zKey⟩ := validators_getElem?_of_validatorKeys_prefix
        (validatorKeys_prefix_and_distinct_of_chainSteps tail.chainSteps).1 before
      have equal : z = w := Option.some.inj (zFound.symm.trans after)
      have assigned := Consensus.Internal.assigned_of_active active
      apply Finset.mem_image.mpr
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Array.getElem?_eq_some_iff.mp after).1, ?_⟩, ?_⟩
      · simp only [after, Option.any_some, before, Option.all_some, kept.activationEpoch assigned,
          bne_iff_ne, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
        have live : getCurrentEpoch x.state < v.exitEpoch := by
          simpa only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] using
            (show v.activationEpoch ≤ getCurrentEpoch x.state ∧
              getCurrentEpoch x.state < v.exitEpoch from by simpa [isActiveValidator] using active)
            |>.2
        exact ⟨assigned, Or.inr live⟩
      · simp only [key, keyAt, after, Option.map_some, Option.getD_some]
        exact (equal ▸ zKey).trans same
    · obtain ⟨recent, notPrevious⟩ := Finset.mem_sdiff.mp recent
      have support := (Finset.mem_filter.mp recent).1
      obtain ⟨i, w, after, same, active⟩ : ∃ i w, y.state.validators.data[i]? = some w ∧
          w.pubkey = k ∧ (isActiveValidator w (getCurrentEpoch y.state) = true ∨
            isActiveValidator w (getPreviousEpoch y.state) = true) := by
        rcases Finset.mem_union.mp support with now | prev
        · obtain ⟨i, w, found, same, active⟩ :=
            (mem_keysAt_epoch (Nat.lt_trans early (by decide)) _ k).mp now
          exact ⟨i, w, found, same, Or.inl active⟩
        · obtain ⟨i, w, found, same, active⟩ :=
            (mem_keysAt_epoch (Nat.lt_trans early (by decide)) _ k).mp prev
          exact ⟨i, w, found, same, Or.inr active⟩
      have assigned := active.elim Consensus.Internal.assigned_of_active
        Consensus.Internal.assigned_of_active
      apply Finset.mem_image.mpr
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Array.getElem?_eq_some_iff.mp after).1, ?_⟩, by simp [key, keyAt, after, same]⟩
      simp only [after, Option.any_some, Bool.and_eq_true, bne_iff_ne]
      refine ⟨assigned, ?_⟩
      cases before : x.state.validators.data[i]? with
      | none => rfl
      | some v =>
        by_cases pending : v.activationEpoch = FAR_FUTURE_EPOCH
        · simp [pending]
        · obtain ⟨z, zFound, kept⟩ := life.validators i v before
          have equal : z = w := Option.some.inj (zFound.symm.trans after)
          subst z
          simp only [Option.all_some, Bool.or_eq_true, beq_iff_eq, pending, false_or,
            decide_eq_true_eq]
          by_contra exited
          have exitLe := UInt64.not_lt.mp exited
          have exitAssigned := finiteBelow finiteX exitLe
          have exitSame := kept.exitEpoch exitAssigned
          have epochSame : getCurrentEpoch y.state = getCurrentEpoch x.state := by
            have prevY := getPreviousEpoch_toNat y.state
            have le := UInt64.le_iff_toNat_le.mp later
            have exitNat := UInt64.le_iff_toNat_le.mp exitLe
            simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq,
              exitSame, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at active
            apply UInt64.toNat_inj.mp
            rcases active with now | prev <;> omega
          have oldActive : isActiveValidator v (getPreviousEpoch x.state) = true := by
            have activationSame := kept.activationEpoch pending
            have previousSame : getPreviousEpoch y.state = getPreviousEpoch x.state := by
              apply UInt64.toNat_inj.mp
              simp only [getPreviousEpoch_toNat, epochSame]
            simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq,
              epochSame, previousSame, activationSame, exitSame] at active
            exact active.elim (fun h => (UInt64.not_lt.mpr exitLe h.2).elim)
              (fun h => by simp [isActiveValidator, h.1, h.2])
          have keyEq := validators_getElem?_of_validatorKeys_prefix
            (validatorKeys_prefix_and_distinct_of_chainSteps tail.chainSteps).1 before
          obtain ⟨z, zFound, zKey⟩ := keyEq
          have equal : z = w := Option.some.inj (zFound.symm.trans after)
          have vKey : v.pubkey = k := (equal ▸ zKey).symm.trans same
          apply notPrevious
          refine Finset.mem_sdiff.mpr ⟨(mem_keysAt_epoch xEarly _ k).mpr
            ⟨i, v, before, vKey, oldActive⟩, ?_⟩
          intro activeKey
          obtain ⟨j, u, uFound, uKey, uActive⟩ := (mem_keysAt_epoch xEarly _ k).mp activeKey
          have unique := shared.pubkeysDistinct genesis
          have eq : u = v := List.inj_on_of_nodup_map unique
            (by simpa using Array.mem_of_getElem? uFound)
            (by simpa using Array.mem_of_getElem? before) (uKey.trans vKey.symm)
          subst u
          have live : getCurrentEpoch x.state < v.exitEpoch := by
            have both : v.activationEpoch ≤ getCurrentEpoch x.state ∧
                getCurrentEpoch x.state < v.exitEpoch := by
              simpa only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] using uActive
            exact both.2
          exact UInt64.not_lt.mpr exitLe live
  exact (Finset.card_le_card subset).trans
    ((Finset.card_image_le).trans (windowActivations_le_countPath shared genesis tail early))

/-- Before Electra, the keys that become recent over a branch are at most `A_t` less `N`.

A new recent key is neither active nor previous-only at `x`.

So it adds to the `N` keys active there, and together they follow `A_t`. -/
theorem newRecent_card_le {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y)
    (genesis : Genesis (config := config) (checks := checks) g)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (early : y.fork < .pectra) :
    (recentKeys y.state \ recentKeys x.state).card ≤
      activeCountPath config (referenceCount x + scheduledActivationCount x)
        ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) - referenceCount x := by
  classical
  have whole := active_recent_window_keys shared tail genesis twoSlots early
  have inside : recentKeys y.state \ recentKeys x.state ⊆
      (activeKeys x.state ∪ (recentKeys y.state \
        (keysAt x.state (getActiveValidatorIndices x.state (getPreviousEpoch x.state)) \
          activeKeys x.state))) \ activeKeys x.state := by
    intro k member
    obtain ⟨recent, old⟩ := Finset.mem_sdiff.mp member
    -- A recent key is unslashed now, so it was unslashed at `x` and not recent there.
    have unslashed : ¬ SlashedAt x.state k := fun slashed =>
      (Finset.mem_filter.mp recent).2 (slashedAt_forward tail slashed)
    have notActive : k ∉ activeKeys x.state := fun active => old (by
      unfold recentKeys
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ active, unslashed⟩)
    have notPrevious : k ∉ keysAt x.state
        (getActiveValidatorIndices x.state (getPreviousEpoch x.state)) := fun previous => old (by
      unfold recentKeys
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ previous, unslashed⟩)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
      (Finset.mem_sdiff.mpr ⟨recent, fun both => notPrevious (Finset.mem_sdiff.mp both).1⟩),
      notActive⟩
  have counted := Finset.card_le_card inside
  rw [Finset.card_sdiff_of_subset Finset.subset_union_left] at counted
  unfold referenceCount at whole ⊢
  omega

/-- Before Electra, the stake newly recent over a branch is at most the cap per key of `A_t - N`. -/
theorem newRecent_stake_le {g x y : ForkedBeaconState preset}
    -- A run leads from `g` to `x`.
    (shared : Run config checks g x)
    -- A second run goes on from `x` to `y`.
    (tail : Run config checks x y)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The preset orders its effective-balance caps.
    (caps : CapOrder preset)
    -- The fork of `y` is before Electra.
    (early : y.fork < .pectra) :
    -- The keys recent at `y` but not at `x` weigh at most a bound.
    Models.stake (effectiveWeight y.state) (recentKeys y.state \ recentKeys x.state) ≤
      -- The cap is the largest effective balance before Electra.
      preset.MAX_EFFECTIVE_BALANCE.toNat *
        -- The count path `A_t` starts from the active and scheduled validators at `x`.
        (activeCountPath config (referenceCount x + scheduledActivationCount x)
          -- Here `t` is the number of epochs from `x` to `y`.
          ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) -
            -- The `N` keys active at `x` are taken away.
            referenceCount x) := by
  unfold Models.stake
  calc
    _ ≤ ∑ _key ∈ recentKeys y.state \ recentKeys x.state, preset.MAX_EFFECTIVE_BALANCE.toNat :=
      Finset.sum_le_sum fun key _ =>
        effectiveWeight_le_cap (shared.append tail) genesis caps early key
    _ = preset.MAX_EFFECTIVE_BALANCE.toNat * (recentKeys y.state \ recentKeys x.state).card := by
      simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (newRecent_card_le shared tail genesis twoSlots early)

end Internal

end Apriori

end

end EthLib.Consensus.DirectSafety
