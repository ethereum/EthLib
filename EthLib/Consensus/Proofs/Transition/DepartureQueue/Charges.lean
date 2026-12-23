module

public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
public import EthLib.Consensus.Proofs.Churn
public import EthLib.Consensus.Proofs.Transition.EffectiveKept
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.ExitStep
import EthLib.Consensus.Proofs.Transition.Committees
import Batteries.Data.UInt

/-!
# Departure charges and the Electra crossing

A departure charge is a validator's effective balance.

It is counted when the validator's unset exit epoch becomes assigned.

Every assigned exit at the end of a run was assigned at its start or charged by it.

Electra exits spend balance churn, and consolidations spend their own queue's churn.

The balance queues are specified by [EIP-7251].

[EIP-7251]: https://eips.ethereum.org/EIPS/eip-7251#consensus-layer-1
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The pre-Electra churn limit, in validators, for `size` active validators. -/
def cohortCap (config : Config) (size : Nat) : Nat :=
  -- Before Electra, this validator-count churn bounds the stake that joins a window.
  max config.MIN_PER_EPOCH_CHURN_LIMIT.toNat (size / config.CHURN_LIMIT_QUOTIENT.toNat)

/-- The pre-Electra churn limit cannot decrease as the number of active validators grows. -/
theorem cohortCap_mono {n m : Nat} (le : n ≤ m) :
    cohortCap config n ≤ cohortCap config m := by
  unfold cohortCap
  exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
    Nat.le_trans (Nat.div_le_div_right le) (Nat.le_max_right _ _)⟩

/-- A departure: a validator, its new exit epoch and its effective balance before the step. -/
structure DepartureCharge where
  /-- The position of the validator in the registry. -/
  index : Nat
  /-- The exit epoch that the step assigns. -/
  epoch : Nat
  /-- The effective balance before the step, in Gwei. -/
  amount : Nat

/-- The departure charges of one step, one per validator of its input whose exit it assigns.

A charge reads the effective balance before the step, not after the effective-balance updates. -/
def _root_.EthLib.Consensus.Step.departureCharges {x y : ForkedBeaconState preset}
    (_step : Step config checks x y) : List DepartureCharge :=
  x.state.validators.data.toList.zipIdx.filterMap fun (v, i) =>
    match y.state.validators.data[i]? with
    | none => none
    | some next => if v.exitEpoch == FAR_FUTURE_EPOCH && next.exitEpoch != FAR_FUTURE_EPOCH then
        some { index := i, epoch := next.exitEpoch.toNat, amount := v.effectiveBalance.toNat }
      else none

/-- The departure charges of a run, step by step in order. -/
def _root_.EthLib.Consensus.Run.departureCharges {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → List DepartureCharge
  | _, .nil => []
  | _, .snoc pre step => pre.departureCharges ++ step.departureCharges

/-- The departure charges of two runs in turn are those of the first, then the second. -/
theorem _root_.EthLib.Consensus.Run.departureCharges_append {a b c : ForkedBeaconState preset}
    (one : Run config checks a b) (two : Run config checks b c) :
    (one.append two).departureCharges = one.departureCharges ++ two.departureCharges := by
  induction two with
  | nil => simp [Run.append, Run.departureCharges]
  | snoc two step ih => simp only [Run.append, Run.departureCharges, ih, List.append_assoc]

/-- A step charges each validator whose exit it assigns, at its effective balance before it. -/
theorem _root_.EthLib.Consensus.Step.mem_departureCharges {x y : ForkedBeaconState preset}
    (step : Step config checks x y) {i : Nat} {v w : Validator}
    (before : x.state.validators.data[i]? = some v) (after : y.state.validators.data[i]? = some w)
    (unset : v.exitEpoch = FAR_FUTURE_EPOCH) (assigned : w.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    { index := i, epoch := w.exitEpoch.toNat, amount := v.effectiveBalance.toNat } ∈
        step.departureCharges := by
  refine List.mem_filterMap.mpr ⟨(v, i), ?_, ?_⟩
  · simpa only [List.mem_zipIdx_iff_getElem?, Array.getElem?_toList] using before
  · simp [after, unset, assigned]

/-- An existing validator whose exit becomes assigned over a run has a charge, at every fork.

The step that assigns its exit charges it, and the upgrade to PQ is part of a step. -/
theorem _root_.EthLib.Consensus.Run.departure_charged_of_assigned
    {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (i : Nat) (old current : Validator)
    (before : x.state.validators.data[i]? = some old)
    (after : y.state.validators.data[i]? = some current)
    (unset : old.exitEpoch = FAR_FUTURE_EPOCH)
    (assigned : current.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    ∃ charge ∈ tail.departureCharges, charge.index = i := by
  induction tail generalizing current with
  | nil =>
    have same : old = current := Option.some.inj (before.symm.trans after)
    exact False.elim (assigned (same ▸ unset))
  | @snoc middle last pre step ih =>
    -- The registry never shrinks, so the validator is present before the last step too.
    have present : i < middle.state.validators.data.size :=
      Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp before).1 pre.validators_size_le
    have found : middle.state.validators.data[i]? = some middle.state.validators.data[i] := by
      simp [present]
    by_cases pending : middle.state.validators.data[i].exitEpoch = FAR_FUTURE_EPOCH
    · refine ⟨⟨i, current.exitEpoch.toNat, middle.state.validators.data[i].effectiveBalance.toNat⟩,
        List.mem_append_right _ ?_, rfl⟩
      apply List.mem_filterMap.mpr
      refine ⟨(middle.state.validators.data[i], i), ?_, ?_⟩
      · simpa only [List.mem_zipIdx_iff_getElem?, Array.getElem?_toList] using found
      · simp [after, pending, assigned]
    · obtain ⟨charge, member, index⟩ := ih _ found pending
      exact ⟨charge, List.mem_append_left _ member, index⟩

/-- Every recorded charge names a validator whose exit stays assigned, no later than the charge.

This holds at every fork.

The upgrade to PQ can lower the exit after the charge, but it never raises or unsets it.

So the charge bounds the exit from above only.

Across PQ it does not bound how early the stake leaves. -/
theorem _root_.EthLib.Consensus.Run.departure_charge_exit_le
    {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (charge : DepartureCharge) (member : charge ∈ tail.departureCharges) :
    ∃ v, y.state.validators.data[charge.index]? = some v ∧
      v.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ v.exitEpoch.toNat ≤ charge.epoch := by
  induction tail with
  | nil => simp [Run.departureCharges] at member
  | snoc pre step ih =>
    rcases List.mem_append.mp member with earlier | latest
    · -- An earlier charge: the step keeps the exit assigned and can only lower it.
      obtain ⟨v, found, set, epoch⟩ := ih earlier
      obtain ⟨w, foundLater, -, lowered⟩ := step.loweredLifecycle.validators charge.index v found
      exact ⟨w, foundLater, (lowered set).1,
        (UInt64.le_iff_toNat_le.mp (lowered set).2).trans epoch⟩
    · -- A charge of the step: the exit is the one the step assigns.
      obtain ⟨⟨old, i⟩, _, added⟩ := List.mem_filterMap.mp latest
      dsimp only at added
      split at added
      · cases added
      · rename_i v found
        split at added
        · rename_i set
          cases Option.some.inj added
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at set
          exact ⟨v, found, set.2, Nat.le_refl _⟩
        · cases added

/-- Every recorded charge names a validator whose exit stays assigned, at every fork.

The upgrade to PQ can lower that exit, but it never unsets it. -/
theorem _root_.EthLib.Consensus.Run.departure_charge_assigned
    {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (charge : DepartureCharge) (member : charge ∈ tail.departureCharges) :
    ∃ v, y.state.validators.data[charge.index]? = some v ∧ v.exitEpoch ≠ FAR_FUTURE_EPOCH :=
  let ⟨v, found, set, _⟩ := tail.departure_charge_exit_le charge member
  ⟨v, found, set⟩

/-- An existing validator whose exit becomes assigned has a charge at that exit epoch or later.

This holds at every fork: by the lemma above, a charge bounds its exit from above. -/
theorem _root_.EthLib.Consensus.Run.departure_charge_ge_of_assigned
    {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (i : Nat) (old current : Validator)
    (before : x.state.validators.data[i]? = some old)
    (after : y.state.validators.data[i]? = some current)
    (unset : old.exitEpoch = FAR_FUTURE_EPOCH)
    (assigned : current.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    ∃ charge ∈ tail.departureCharges,
      charge.index = i ∧ current.exitEpoch.toNat ≤ charge.epoch := by
  obtain ⟨charge, member, index⟩ :=
    tail.departure_charged_of_assigned i old current before after unset assigned
  obtain ⟨v, found, -, epoch⟩ := tail.departure_charge_exit_le charge member
  rw [index, after, Option.some.injEq] at found
  subst found
  exact ⟨charge, member, index, epoch⟩

/-- An existing validator whose exit becomes assigned has a charge at that exit epoch.

The run must not cross into PQ.

Its upgrade lowers to the fork epoch the exit of an unregistered validator that exits later.

A charge made before then keeps the exit epoch it assigned.
-/
theorem _root_.EthLib.Consensus.Run.departure_charge_of_assigned
    -- A run leads from `x` to `y`.
    {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (i : Nat) (old current : Validator)
    -- The validator at position `i` of `x` is `old`.
    (before : x.state.validators.data[i]? = some old)
    -- The validator at position `i` of `y` is `current`.
    (after : y.state.validators.data[i]? = some current)
    -- The exit epoch of `old` is unset.
    (unset : old.exitEpoch = FAR_FUTURE_EPOCH)
    -- The exit epoch of `current` is assigned.
    (assigned : current.exitEpoch ≠ FAR_FUTURE_EPOCH)
    (within : PqUncrossed x.fork y.fork) :
    -- Some departure charge of the run is at position `i`.
    ∃ charge ∈ tail.departureCharges,
      -- The charge is at the exit epoch of `current`.
      charge.index = i ∧ charge.epoch = current.exitEpoch.toNat := by
  induction tail generalizing current with
  | nil =>
    have same : old = current := Option.some.inj (before.symm.trans after)
    exact False.elim (assigned (same ▸ unset))
  | snoc pre step ih =>
    obtain ⟨preWithin, stepWithin⟩ :=
      within_pq_split (fork_le_of_chainSteps pre.chainSteps) step.chainStep.fork_le within
    obtain ⟨middle, found, _⟩ := (pre.registryLifecycle preWithin).validators i old before
    by_cases pending : middle.exitEpoch = FAR_FUTURE_EPOCH
    · refine ⟨⟨i, current.exitEpoch.toNat, middle.effectiveBalance.toNat⟩,
        List.mem_append_right _ ?_, rfl, rfl⟩
      apply List.mem_filterMap.mpr
      refine ⟨(middle, i), ?_, ?_⟩
      · simpa only [List.mem_zipIdx_iff_getElem?, Array.getElem?_toList] using found
      · simp [after, pending, assigned]
    · obtain ⟨charge, member, index, epoch⟩ := ih middle found pending preWithin
      obtain ⟨last, lastFound, kept⟩ :=
        (RegistryLifecycle.chainStep step.chainStep stepWithin).validators i middle found
      have same : last = current := Option.some.inj (lastFound.symm.trans after)
      refine ⟨charge, List.mem_append_left _ member, index, ?_⟩
      rw [epoch, ← kept.exitEpoch pending, same]

/-- Every recorded charge names an exit that remains assigned at the interval endpoint.

The run must not cross into PQ.

Its upgrade lowers to the fork epoch the exit of an unregistered validator that exits later.

A charge made before then keeps the exit epoch it assigned.
-/
theorem _root_.EthLib.Consensus.Run.departure_charge_exit
    {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (charge : DepartureCharge) (member : charge ∈ tail.departureCharges)
    (within : PqUncrossed x.fork y.fork) :
    ∃ v, y.state.validators.data[charge.index]? = some v ∧
      v.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ v.exitEpoch.toNat = charge.epoch := by
  induction tail with
  | nil => simp [Run.departureCharges] at member
  | snoc pre step ih =>
    obtain ⟨preWithin, stepWithin⟩ :=
      within_pq_split (fork_le_of_chainSteps pre.chainSteps) step.chainStep.fork_le within
    rcases List.mem_append.mp member with earlier | latest
    · obtain ⟨v, found, assigned, epoch⟩ := ih earlier preWithin
      obtain ⟨w, foundLater, kept⟩ :=
        (RegistryLifecycle.chainStep step.chainStep stepWithin).validators charge.index v found
      exact ⟨w, foundLater, by simpa [kept.exitEpoch assigned] using assigned,
        by simpa [kept.exitEpoch assigned] using epoch⟩
    · obtain ⟨⟨old, i⟩, _, added⟩ := List.mem_filterMap.mp latest
      dsimp only at added
      split at added
      · cases added
      · rename_i v found
        split at added
        · rename_i assigned
          cases Option.some.inj added
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at assigned
          exact ⟨v, found, assigned.2, rfl⟩
        · cases added

/-- An exit already assigned at the reference state is never charged again, at every fork.

The upgrade to PQ can lower an assigned exit, but it never unsets it. -/
theorem _root_.EthLib.Consensus.Run.departure_charge_ne_of_assigned
    {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    (assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH)
    (charge : DepartureCharge) (member : charge ∈ tail.departureCharges) :
    charge.index ≠ i := by
  induction tail with
  | nil => simp [Run.departureCharges] at member
  | snoc pre step ih =>
    rcases List.mem_append.mp member with earlier | latest
    · exact ih earlier
    · obtain ⟨w, foundLater, -, exit⟩ := pre.loweredLifecycle.validators i v found
      have still := (exit assigned).1
      obtain ⟨⟨old, index⟩, present, added⟩ := List.mem_filterMap.mp latest
      dsimp only at added
      split at added
      · cases added
      · split at added
        · rename_i pending
          cases Option.some.inj added
          intro equal
          change index = i at equal
          subst index
          have oldFound : _ = some old :=
            (List.mem_zipIdx_iff_getElem?.mp present)
          rw [Array.getElem?_toList] at oldFound
          have same := Option.some.inj (oldFound.symm.trans foundLater)
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at pending
          exact still (same ▸ pending.1)
        · cases added

/-- A departure charge of a run splits the run at the step that assigns its exit. -/
theorem _root_.EthLib.Consensus.Run.departure_charge_site {x y : ForkedBeaconState preset}
    -- A run leads from `x` to `y`, and `charge` is a departure charge.
    (tail : Run config checks x y) (charge : DepartureCharge)
    -- The charge is one of the departure charges of the run.
    (member : charge ∈ tail.departureCharges) :
    -- The run is a run `pre` to `a`, a step from `a` to `b`, then a run `post` to `y`.
    ∃ a b, ∃ pre : Run config checks x a, ∃ step : Step config checks a b,
      ∃ post : Run config checks b y, (pre.snoc step).append post = tail ∧
        -- The validator at the charged position is `v` in `a`.
        ∃ v w, a.state.validators.data[charge.index]? = some v ∧
          -- The validator at the charged position is `w` in `b`.
          b.state.validators.data[charge.index]? = some w ∧
          -- The exit epoch of `v` is unset.
          v.exitEpoch = FAR_FUTURE_EPOCH ∧
          -- The exit epoch of `w` is assigned.
          w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
          -- The charge holds the effective balance of `v`, before the step.
          charge.amount = v.effectiveBalance.toNat ∧
          -- The charge is at the exit epoch of `w`.
          charge.epoch = w.exitEpoch.toNat := by
  induction tail with
  | nil => simp [Run.departureCharges] at member
  | @snoc a b pre step ih =>
    rcases List.mem_append.mp member with old | added
    · obtain ⟨first, last, initial, call, remaining, equal, witness⟩ := ih old
      refine ⟨first, last, initial, call, remaining.snoc step, ?_, witness⟩
      simp only [Run.append, equal]
    · obtain ⟨⟨v, i⟩, found, charged⟩ := List.mem_filterMap.mp added
      have found : a.state.validators.data[i]? = some v := by
        simpa only [List.mem_zipIdx_iff_getElem?, Array.getElem?_toList] using found
      dsimp only at charged
      split at charged
      · cases charged
      · rename_i w located
        split at charged
        · rename_i assigned
          cases Option.some.inj charged
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at assigned
          exact ⟨a, b, pre, step, .nil, rfl, v, w, found, located,
            assigned.1, assigned.2, rfl, rfl⟩
        · cases charged

/-- Every assigned exit at the end of a run was assigned at its start or charged. -/
private theorem _root_.EthLib.Consensus.Run.departure_origin_of_fresh
    -- A run from `x` to `y`, and a position `i` of the registry.
    {x y : ForkedBeaconState preset} (tail : Run config checks x y) (i : Nat)
    -- Each step of the run that appends a validator at position `i` gives it no exit epoch.
    (fresh : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ v, u.state.validators.data.size ≤ i →
        w.state.validators.data[i]? = some v → v.exitEpoch = FAR_FUTURE_EPOCH)
    -- The validator at position `i` of `y` is `v`.
    (v : Validator) (found : y.state.validators.data[i]? = some v)
    -- The exit epoch of `v` is assigned.
    (assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH)
    (within : PqUncrossed x.fork y.fork) :
    -- The validator at position `i` of `x` has the same exit epoch.
    (∃ old, x.state.validators.data[i]? = some old ∧ old.exitEpoch = v.exitEpoch) ∨
      -- Or some departure charge of the run is at position `i` and at that exit epoch.
      ∃ charge ∈ tail.departureCharges, charge.index = i ∧ charge.epoch = v.exitEpoch.toNat := by
  induction tail generalizing v with
  | nil => exact Or.inl ⟨v, found, rfl⟩
  | @snoc middle last pre step ih =>
    obtain ⟨preWithin, stepWithin⟩ :=
      within_pq_split (fork_le_of_chainSteps pre.chainSteps) step.chainStep.fork_le within
    by_cases present : i < middle.state.validators.data.size
    · let old := middle.state.validators.data[i]
      have oldFound : middle.state.validators.data[i]? = some old := by simp [old, present]
      by_cases pending : old.exitEpoch = FAR_FUTURE_EPOCH
      · -- The last step assigns the exit, so it charges the validator.
        obtain ⟨charge, member, index, epoch⟩ :=
          (Run.nil.snoc step).departure_charge_of_assigned i old v oldFound found pending assigned
            stepWithin
        exact Or.inr ⟨charge, List.mem_append_right _ member, index, epoch⟩
      · -- The last step keeps the exit, which the run before it accounts for.
        obtain ⟨w, current, kept⟩ :=
          (RegistryLifecycle.chainStep step.chainStep stepWithin).validators i old oldFound
        have same : w = v := Option.some.inj (current.symm.trans found)
        have exit : v.exitEpoch = old.exitEpoch := same ▸ kept.exitEpoch pending
        rcases ih (fun step' member => fresh step' (.earlier member step)) old oldFound
          pending preWithin with inherited | charged
        · obtain ⟨initial, initialFound, epoch⟩ := inherited
          exact Or.inl ⟨initial, initialFound, epoch.trans exit.symm⟩
        · obtain ⟨charge, member, index, epoch⟩ := charged
          exact Or.inr ⟨charge, List.mem_append_left _ member, index,
            by simpa [exit] using epoch⟩
    · -- The last step appends the validator, with no exit.
      exact absurd (fresh step (.last pre step) v (Nat.le_of_not_lt present) found) assigned

/-- Every assigned exit of a validator present at the start was inherited or charged.

The run must not cross into PQ.

Its upgrade lowers to the fork epoch the exit of an unregistered validator that exits later.

A charge made before then keeps the exit epoch it assigned.
-/
private theorem _root_.EthLib.Consensus.Run.departure_origin
    {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (i : Nat) (inside : i < x.state.validators.data.size)
    (v : Validator) (found : y.state.validators.data[i]? = some v)
    (assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH)
    (within : PqUncrossed x.fork y.fork) :
    (∃ old, x.state.validators.data[i]? = some old ∧ old.exitEpoch = v.exitEpoch) ∨
      ∃ charge ∈ tail.departureCharges, charge.index = i ∧ charge.epoch = v.exitEpoch.toNat := by
  induction tail generalizing v with
  | nil => exact Or.inl ⟨v, found, rfl⟩
  | @snoc middle last pre step ih =>
    obtain ⟨preWithin, stepWithin⟩ :=
      within_pq_split (fork_le_of_chainSteps pre.chainSteps) step.chainStep.fork_le within
    -- The registry never shrinks, so the validator is present before the last step too.
    have present : i < middle.state.validators.data.size :=
      Nat.lt_of_lt_of_le inside pre.validators_size_le
    let old := middle.state.validators.data[i]
    have oldFound : middle.state.validators.data[i]? = some old := by simp [old, present]
    by_cases pending : old.exitEpoch = FAR_FUTURE_EPOCH
    · obtain ⟨charge, member, index, epoch⟩ :=
        (Run.nil.snoc step).departure_charge_of_assigned i old v oldFound found pending assigned
          stepWithin
      exact Or.inr ⟨charge, List.mem_append_right _ member, index, epoch⟩
    · obtain ⟨w, current, kept⟩ :=
        (RegistryLifecycle.chainStep step.chainStep stepWithin).validators i old oldFound
      have same : w = v := Option.some.inj (current.symm.trans found)
      have exit : v.exitEpoch = old.exitEpoch := same ▸ kept.exitEpoch pending
      rcases ih old oldFound pending preWithin with inherited | charged
      · obtain ⟨initial, initialFound, epoch⟩ := inherited
        exact Or.inl ⟨initial, initialFound, epoch.trans exit.symm⟩
      · obtain ⟨charge, member, index, epoch⟩ := charged
        exact Or.inr ⟨charge, List.mem_append_left _ member, index, by simpa [exit] using epoch⟩

/-- The baseline lookup either selects this exit's charge or falls back to an inherited exit. -/
theorem _root_.EthLib.Consensus.Run.departure_baseline
    -- A run leads from `x` to `y`.
    {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    -- The position `i` is inside the registry of `x`, the start of the run.
    (i : Nat) (inside : i < x.state.validators.data.size) (v : Validator)
    -- The validator at position `i` in `y` is `v`.
    (found : y.state.validators.data[i]? = some v)
    -- The exit epoch of `v` is assigned.
    (assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH)
    (within : PqUncrossed x.fork y.fork) :
    -- The result depends on the first departure charge of the run at position `i`.
    match tail.departureCharges.find? (fun c => c.index == i) with
    -- With such a charge, it is at position `i` and at the exit epoch of `v`.
    | some charge => charge.index = i ∧ charge.epoch = v.exitEpoch.toNat
    -- Without one, `x` holds a validator at position `i` with the exit epoch of `v`.
    | none => ∃ old, x.state.validators.data[i]? = some old ∧ old.exitEpoch = v.exitEpoch := by
  cases selected : tail.departureCharges.find? (fun c => c.index == i) with
  | some charge =>
    have index : charge.index = i := by simpa using List.find?_some selected
    obtain ⟨w, present, _, epoch⟩ :=
      tail.departure_charge_exit charge (List.mem_of_find?_eq_some selected) within
    rw [index] at present
    have same : w = v := Option.some.inj (present.symm.trans found)
    exact ⟨index, by simpa [same] using epoch.symm⟩
  | none =>
    rcases tail.departure_origin i inside v found assigned within with inherited | charged
    · exact inherited
    · obtain ⟨charge, member, index, _⟩ := charged
      exact False.elim ((List.find?_eq_none.mp selected charge member) (by simp [index]))

/-- Before PQ, every assigned exit at the end of a run was assigned at its start or charged.

The charge has the position of the validator and its exit epoch.

From PQ a deposit can give its new validator an exit, and the upgrade to PQ lowers exits. -/
theorem _root_.EthLib.Consensus.Run.exit_inherited_or_charged
    {x y : ForkedBeaconState preset} (tail : Run config checks x y) (i : Nat) (v : Validator)
    (found : y.state.validators.data[i]? = some v)
    (assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH) (beforePq : y.fork < .pq) :
    (∃ old, x.state.validators.data[i]? = some old ∧ old.exitEpoch = v.exitEpoch) ∨
      ∃ charge ∈ tail.departureCharges, charge.index = i ∧ charge.epoch = v.exitEpoch.toNat :=
  -- A step before PQ gives each validator that it appends no exit.
  tail.departure_origin_of_fresh i (fun step member w large read => by
      obtain ⟨-, post, -⟩ := tail.contains_split step member
      exact (step.new_validators_unassigned
        (Nat.lt_of_le_of_lt (fork_le_of_chainSteps post.chainSteps) beforePq) i w large read).2)
    v found assigned (.of_lt_pq beforePq)

/-- Queueing deposits keeps the queue fields and the effective balances of activated validators. -/
private structure ElectraQueuesKept (a b : BeaconState preset .pectra) : Prop where
  slot : b.slot = a.slot
  exitEpoch : b.earliestExitEpoch = a.earliestExitEpoch
  exitCapacity : b.exitBalanceToConsume = a.exitBalanceToConsume
  consolidationCapacity : b.consolidationBalanceToConsume = a.consolidationBalanceToConsume
  size : b.validators.data.size = a.validators.data.size
  validators : ∀ (i : Nat) (v : Validator), a.validators.data[i]? = some v →
    ∃ w : Validator, b.validators.data[i]? = some w ∧
      w.activationEpoch = v.activationEpoch ∧ w.exitEpoch = v.exitEpoch ∧
      (v.activationEpoch ≠ FAR_FUTURE_EPOCH → w.effectiveBalance = v.effectiveBalance)

private theorem ElectraQueuesKept.refl (a : BeaconState preset .pectra) :
    ElectraQueuesKept a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ v found => ⟨v, found, rfl, rfl, fun _ => rfl⟩⟩

private theorem ElectraQueuesKept.trans {a b c : BeaconState preset .pectra}
    (ab : ElectraQueuesKept a b) (bc : ElectraQueuesKept b c) : ElectraQueuesKept a c := by
  refine ⟨bc.slot.trans ab.slot, bc.exitEpoch.trans ab.exitEpoch,
    bc.exitCapacity.trans ab.exitCapacity,
    bc.consolidationCapacity.trans ab.consolidationCapacity, bc.size.trans ab.size, ?_⟩
  intro i v found
  obtain ⟨w, hw, ha, he, hb⟩ := ab.validators i v found
  obtain ⟨z, hz, hza, hze, hzb⟩ := bc.validators i w hw
  exact ⟨z, hz, hza.trans ha, hze.trans he,
    fun assigned => (hzb (ha ▸ assigned)).trans (hb assigned)⟩

private theorem queues_preActivation {a b : BeaconState preset .pectra}
    {index : ValidatorIndex}
    (pending : ∀ v, a.validators.data[index.toNat]? = some v →
      v.activationEpoch = FAR_FUTURE_EPOCH)
    (ok : queuePreActivation a (by decide) index = .ok b) : ElectraQueuesKept a b := by
  simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at ok
  obtain ⟨v, found, _, _, _, _, _, balance, _, validator, rfl⟩ := ok
  obtain ⟨_, rfl⟩ := setBalance_ok balance
  obtain ⟨inside, rfl⟩ := setValidator_ok validator
  have read : a.validators.data[index.toNat]? = some v := by
    unfold getValidator at found
    split at found <;> simp_all
  refine ⟨rfl, rfl, rfl, rfl, by simp [BeaconState.putValidator, BeaconState.putBalance], ?_⟩
  intro i old oldFound
  simp only [BeaconState.putValidator, BeaconState.putBalance,
    Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set]
  split
  · rename_i equal
    subst i
    have same := Option.some.inj (oldFound.symm.trans read)
    subst old
    exact ⟨{ v with effectiveBalance := 0, activationEligibilityEpoch := FAR_FUTURE_EPOCH },
      rfl, rfl, rfl, fun assigned => False.elim (assigned (pending v read))⟩
  · exact ⟨old, oldFound, rfl, rfl, fun _ => rfl⟩

private theorem queues_compounding {a b : BeaconState preset .pectra} {index : Nat}
    (ok : queueCompoundingExcess a (by decide) index = .ok b) : ElectraQueuesKept a b := by
  rcases queueCompoundingExcess_cases ok with rfl | ⟨_, -, -, queueOk⟩
  · exact .refl _
  · obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes queueOk
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ v found => ⟨v, found, rfl, rfl, fun _ => rfl⟩⟩

private theorem queues_preActivation_fold (a b : BeaconState preset .pectra)
    (ok : (preActivationIndices a).foldlM
      (fun s i => queuePreActivation s (by decide) i) a = .ok b) :
    ElectraQueuesKept a b := by
  have pending : ∀ index ∈ preActivationIndices a, ∃ v,
      a.validators.data[index.toNat]? = some v ∧ v.activationEpoch = FAR_FUTURE_EPOCH :=
    fun _ member => preActivation_waiting
      (BeaconState.RegistryWithinLimit.indexable (a.validators.size_le (by decide))) member
  generalize hs : preActivationIndices a = xs at ok
  rw [hs] at pending
  have run : ∀ (xs : List ValidatorIndex) (s t : BeaconState preset .pectra),
      (∀ index ∈ xs, ∃ v, a.validators.data[index.toNat]? = some v ∧
        v.activationEpoch = FAR_FUTURE_EPOCH) → ElectraQueuesKept a s →
      xs.foldlM (fun s i => queuePreActivation s (by decide) i) s = .ok t →
      ElectraQueuesKept a t := by
    intro xs
    induction xs with
    | nil => intro s t _ kept ok; cases ok; exact kept
    | cons i rest ih =>
      intro s t pending kept ok
      obtain ⟨m, step, tail⟩ := bind_ok_iff.mp ok
      have queued := queues_preActivation (a := s) (b := m) (index := i) (by
        intro v found
        obtain ⟨old, oldFound, waiting⟩ := pending i (by simp)
        obtain ⟨w, hw, ha, _, _⟩ := kept.validators i.toNat old oldFound
        have same := Option.some.inj (found.symm.trans hw)
        exact same ▸ ha.trans waiting) step
      exact ih m t (fun i hi => pending i (List.mem_cons_of_mem _ hi))
        (kept.trans queued) tail
  exact run xs a b pending (.refl a) ok

private theorem ElectraQueuesKept.active {a b : BeaconState preset .pectra}
    (kept : ElectraQueuesKept a b) (bound : Epoch) : ActiveKept bound a b := by
  intro epoch _ i
  cases found : a.validators.data[i]? with
  | none =>
    have outside := Array.getElem?_eq_none_iff.mp found
    simp [isActiveAt, found, Array.getElem?_eq_none (kept.size ▸ outside)]
  | some v =>
    obtain ⟨w, hw, ha, he, _⟩ := kept.validators i v found
    simp [isActiveAt, found, hw, isActiveValidator, ha, he]

private theorem ElectraQueuesKept.total {a b : BeaconState preset .pectra}
    (kept : ElectraQueuesKept a b) : getTotalActiveBalance b = getTotalActiveBalance a := by
  have epoch : getCurrentEpoch b = getCurrentEpoch a := by
    simp only [getCurrentEpoch, kept.slot]
  have active := kept.active (getCurrentEpoch a)
  have checked := active.getActiveValidatorIndicesChecked_eq (UInt64.le_refl _)
  have sum : sumMarked b.validators.data
      (markIndices b.validators.data.size (getActiveValidatorIndices a (getCurrentEpoch a))) =
      sumMarked a.validators.data
      (markIndices a.validators.data.size (getActiveValidatorIndices a (getCurrentEpoch a))) := by
    rw [sumMarked_eq_sum, sumMarked_eq_sum, kept.size]
    congr 1
    apply List.map_congr_left
    intro i member
    by_cases marked : (markIndices a.validators.data.size
        (getActiveValidatorIndices a (getCurrentEpoch a)))[i]?.getD false = true
    · have inside := List.mem_range.mp member
      rw [getElem?_markIndices, ite_eq_left inside, Option.getD_some,
        List.any_eq_true] at marked
      obtain ⟨index, listed, equal⟩ := marked
      have isActive := (mem_getActiveValidatorIndices (state := a)
        (a.validators.size_le (by decide))).mp listed
      rw [beq_iff_eq.mp equal] at isActive
      obtain ⟨v, found, act⟩ := isActive
      obtain ⟨w, hw, _, _, hb⟩ := kept.validators i v found
      simp [found, hw, hb (Consensus.Internal.assigned_of_active act)]
    · simp [marked]
  unfold getTotalActiveBalance
  rw [epoch, checked, getActiveValidatorIndicesChecked_of_within (state := a)
    (a.validators.size_le (by decide))]
  simp only [bind, Except.bind]
  rw [kept.size] at sum
  simp only [getTotalBalance, kept.size, sum]

/-- The Electra upgrade keeps the epoch and opens the exit queue after every scheduled exit. -/
theorem electra_crossing_queues {pre : BeaconState preset .dencun}
    -- The upgrade to Electra takes `pre` to `post`.
    {post : BeaconState preset .pectra} (ok : upgradeToElectra config pre = .ok post) :
    -- The current epoch stays.
    getCurrentEpoch post = getCurrentEpoch pre ∧
    -- Each assigned exit epoch of `pre` is before the earliest exit epoch of `post`.
    (∀ (i : Nat) (v : Validator), pre.validators.data[i]? = some v →
      v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      v.exitEpoch < post.earliestExitEpoch (by decide)) ∧
    -- The exit balance to consume of `post` is its exit churn limit.
    exitChurnLimitAtFork config post = .ok (post.exitBalanceToConsume (by decide)) ∧
    -- The consolidation balance to consume of `post` is its consolidation churn limit.
    getConsolidationChurnLimit config post =
      .ok (post.consolidationBalanceToConsume (by decide)) := by
  simp only [upgradeToElectra, bind_ok_iff] at ok
  obtain ⟨activation, activationOk, earliest, earliestOk, exitRate, exitOk,
    consolidationRate, consolidationOk, middle, queued, compounded⟩ := ok
  -- Both folds preserve the initialized queues and the active balance used to fill them.
  have first := queues_preActivation_fold _ _ queued
  have kept := foldlM_ok_invariant (ElectraQueuesKept _)
    (fun _ _ _ before step => before.trans (queues_compounding step)) first compounded
  refine ⟨by simpa only [getCurrentEpoch, carryFields] using
      congrArg (computeEpochAtSlot preset) kept.slot,
    ?_, ?_, ?_⟩
  · intro i v found assigned
    rw [kept.exitEpoch]
    have latest : ∀ (vs : List Validator) (start : UInt64),
        start ≤ vs.foldl (fun latest validator =>
          if validator.exitEpoch = FAR_FUTURE_EPOCH then latest
          else max latest validator.exitEpoch) start ∧
        ∀ w ∈ vs, w.exitEpoch ≠ FAR_FUTURE_EPOCH →
          w.exitEpoch ≤ vs.foldl (fun latest validator =>
            if validator.exitEpoch = FAR_FUTURE_EPOCH then latest
            else max latest validator.exitEpoch) start := by
      intro vs
      induction vs with
      | nil => intro start; exact ⟨UInt64.le_refl _, by simp⟩
      | cons w rest ih =>
        intro start
        obtain ⟨monotone, members⟩ := ih
          (if w.exitEpoch = FAR_FUTURE_EPOCH then start else max start w.exitEpoch)
        have startLe : start ≤
            (if w.exitEpoch = FAR_FUTURE_EPOCH then start else max start w.exitEpoch) := by
          split
          · exact UInt64.le_refl _
          · rw [UInt64.le_iff_toNat_le, UInt64.toNat_max]
            exact Nat.le_max_left _ _
        refine ⟨UInt64.le_trans startLe monotone, ?_⟩
        intro u member set
        rcases List.mem_cons.mp member with rfl | member
        · apply UInt64.le_trans _ monotone
          rw [ite_eq_right set, UInt64.le_iff_toNat_le, UInt64.toNat_max]
          exact Nat.le_max_right _ _
        · exact members u member set
    have bound := (latest pre.validators.data.toList activation).2 v
      (by simpa using Array.mem_of_getElem? found) assigned
    have addition := Uint64.addChecked_ok_iff.mp
      (mapError_ok_iff.mp (liftAccessor_ok.mp earliestOk))
    rw [← Array.foldl_toList] at addition
    change v.exitEpoch < earliest
    rw [UInt64.lt_iff_toNat_lt]
    have := UInt64.le_iff_toNat_le.mp bound
    simp only [UInt64.reduceToNat] at addition
    exact Nat.lt_of_le_of_lt this (by rw [addition.2]; exact Nat.lt_succ_self _)
  · have same := kept.total
    rw [kept.exitCapacity]
    change getActivationExitChurnLimit config post = .ok exitRate
    unfold getActivationExitChurnLimit getBalanceChurnLimit
    rw [same]
    exact liftAccessor_ok.mp exitOk
  · have same := kept.total
    rw [kept.consolidationCapacity]
    change getConsolidationChurnLimit config post = .ok consolidationRate
    unfold getConsolidationChurnLimit getActivationExitChurnLimit getBalanceChurnLimit
    rw [same]
    exact liftAccessor_ok.mp consolidationOk

/-- A run from before Electra that reaches it splits at one step from a fork before Electra. -/
theorem split_electra_crossing {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (early : x.fork < .pectra) (late : .pectra ≤ y.fork) :
    ∃ u v, ∃ head : Run config checks x u, ∃ step : Step config checks u v,
      ∃ rest : Run config checks v y,
        u.fork < .pectra ∧ .pectra ≤ v.fork ∧ (head.snoc step).append rest = tail := by
  induction tail with
  | nil => exact False.elim (Nat.not_lt_of_ge late early)
  | @snoc middle last pre step ih =>
    by_cases crossed : .pectra ≤ middle.fork
    · obtain ⟨u, v, head, crossing, rest, before, after, same⟩ := ih crossed
      exact ⟨u, v, head, crossing, rest.snoc step, before, after,
        congrArg (fun run => run.snoc step) same⟩
    · exact ⟨middle, last, pre, step, .nil, Nat.lt_of_not_ge crossed, late, rfl⟩

end EthLib.Consensus.DirectSafety
