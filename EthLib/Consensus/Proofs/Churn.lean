module

public import EthLib.Base.Except
public import EthLib.Base.Proofs.MapM
public import EthLib.Base.Proofs.Uint64
public import EthLib.Consensus.Churn
import Batteries.Data.UInt
import EthLib.Consensus.Proofs.Time

/-!
# Proofs: the balance churn

The churn queue places an amount no earlier than its first open epoch.

It spends exactly that amount.

A successful exit or consolidation has a named run, which gives its result.

Other theorems give the churn limits of Electra and Gloas, and the churn that pending deposits take.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork}

/-- The queue places an amount no earlier than its earliest open epoch and the first epoch.

The churn left plus the amount equals the churn available at the first open epoch.

Each epoch that the queue adds contributes one more full churn to that sum.

If the queue adds epochs, it takes the fewest, so less than one full churn is left in the last. -/
theorem placeInChurnQueue_spend
    {earliestEpoch firstEpoch perEpochChurn churnLeft amount epoch left :
    UInt64}
    (computed :
      placeInChurnQueue earliestEpoch firstEpoch perEpochChurn churnLeft amount = .ok
        (epoch, left)) :
    max earliestEpoch firstEpoch ≤ epoch ∧
      left.toNat + amount.toNat =
        (if earliestEpoch < max earliestEpoch firstEpoch then perEpochChurn else churnLeft).toNat +
          (epoch.toNat - (max earliestEpoch firstEpoch).toNat) * perEpochChurn.toNat ∧
      (epoch = max earliestEpoch firstEpoch ∨ left.toNat < perEpochChurn.toNat) := by
  unfold placeInChurnQueue at computed
  dsimp only at computed
  generalize max earliestEpoch firstEpoch = first at computed ⊢
  generalize (if earliestEpoch < first then perEpochChurn else churnLeft) = available at computed ⊢
  split at computed
  · rename_i fits
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨rfl, rfl⟩ := computed
    have fits := UInt64.le_iff_toNat_le.mp fits
    refine ⟨UInt64.le_refl _, ?_, .inl rfl⟩
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr fits)]
    simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero]
    omega
  · rename_i over
    have over : available.toNat < amount.toNat := by
      rw [UInt64.le_iff_toNat_le] at over
      omega
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨quotient, divided, later, added, product, multiplied, total, summed, rfl, rfl⟩ :=
      computed
    obtain ⟨nonzero, quotientValue⟩ := divChecked_ok_iff.mp divided
    have positive : 0 < perEpochChurn.toNat := by
      rcases Nat.eq_zero_or_pos perEpochChurn.toNat with zero | positive
      · exact absurd (UInt64.toNat_inj.mp (by simpa using zero)) nonzero
      · exact positive
    -- The rest of the amount, less one, on natural numbers.
    have rest : (amount - available - 1).toNat = amount.toNat - available.toNat - 1 := by
      have difference : (amount - available).toNat = amount.toNat - available.toNat :=
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt over))
      have one : (1 : UInt64) ≤ amount - available := by
        rw [UInt64.le_iff_toNat_le, difference]
        show 1 ≤ _
        omega
      rw [UInt64.toNat_sub_of_le _ _ one, difference]
      rfl
    rw [rest] at quotientValue
    have quotientSmall : quotient.toNat < amount.toNat := by
      rw [quotientValue]
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    have additional : (quotient + 1).toNat = quotient.toNat + 1 := by
      have := amount.toNat_lt
      exact toNat_add_of_lt (by simp; omega)
    obtain ⟨_, laterValue⟩ := addChecked_ok_iff.mp added
    obtain ⟨_, productValue⟩ := mulChecked_ok_iff.mp multiplied
    obtain ⟨_, totalValue⟩ := addChecked_ok_iff.mp summed
    rw [additional] at laterValue productValue
    -- The added epochs cover the rest of the amount, with less than one churn to spare.
    have cover : amount.toNat - available.toNat ≤ (quotient.toNat + 1) * perEpochChurn.toNat ∧
        (quotient.toNat + 1) * perEpochChurn.toNat <
          amount.toNat - available.toNat + perEpochChurn.toNat := by
      rw [quotientValue, Nat.add_mul, Nat.one_mul]
      have below := Nat.div_mul_le_self (amount.toNat - available.toNat - 1) perEpochChurn.toNat
      have above := Nat.lt_div_mul_add (a := amount.toNat - available.toNat - 1) positive
      omega
    have enough : amount ≤ total := by
      rw [UInt64.le_iff_toNat_le, totalValue, productValue]
      omega
    rw [UInt64.toNat_sub_of_le _ _ enough, totalValue, productValue, laterValue]
    refine ⟨UInt64.le_iff_toNat_le.mpr (by omega), ?_, .inr ?_⟩
    · rw [Nat.add_sub_cancel_left]
      omega
    · omega

/-- An amount that fits the churn available takes the first open epoch, and leaves the rest. -/
theorem placeInChurnQueue_of_le {earliestEpoch firstEpoch perEpochChurn churnLeft amount : UInt64}
    (fits :
      amount ≤ if earliestEpoch < max earliestEpoch firstEpoch then perEpochChurn else churnLeft) :
    placeInChurnQueue earliestEpoch firstEpoch perEpochChurn churnLeft amount =
      .ok (max earliestEpoch firstEpoch,
        (if earliestEpoch < max earliestEpoch firstEpoch then perEpochChurn else churnLeft) -
          amount) := by
  simp only [placeInChurnQueue, fits, ↓reduceIte, pure, Except.pure]

/-- The queue reads its state only through the first open epoch and the churn available there.

So it places an amount as it would from that epoch, with that churn left. -/
theorem placeInChurnQueue_normalize
    {earliestEpoch firstEpoch perEpochChurn churnLeft amount : UInt64} :
    placeInChurnQueue earliestEpoch firstEpoch perEpochChurn churnLeft amount =
      placeInChurnQueue (max earliestEpoch firstEpoch) firstEpoch perEpochChurn
        (if earliestEpoch < max earliestEpoch firstEpoch then perEpochChurn else churnLeft)
        amount := by
  have same : max (max earliestEpoch firstEpoch) firstEpoch = max earliestEpoch firstEpoch := by
    by_cases order : earliestEpoch ≤ firstEpoch
    · simp only [UInt64.max_def, order, ↓reduceIte, UInt64.le_refl]
    · simp only [UInt64.max_def, order, ↓reduceIte]
  simp only [placeInChurnQueue, same, UInt64.lt_irrefl, ↓reduceIte]

/-- Amounts queued in turn, from an open epoch no earlier than the first epoch allowed.

The queue never moves back, and it spends exactly the amounts, one full churn per added epoch. -/
private theorem placeInChurnQueue_foldlM {firstEpoch perEpochChurn : UInt64} :
    ∀ {amounts : List UInt64} {earliestEpoch churnLeft epoch left : UInt64},
      firstEpoch ≤ earliestEpoch →
      amounts.foldlM (fun (queue : UInt64 × UInt64) amount =>
          placeInChurnQueue queue.1 firstEpoch perEpochChurn queue.2 amount)
        (earliestEpoch, churnLeft) = .ok (epoch, left) →
      earliestEpoch ≤ epoch ∧
        left.toNat + (amounts.map UInt64.toNat).sum =
          churnLeft.toNat + (epoch.toNat - earliestEpoch.toNat) * perEpochChurn.toNat
  | [], earliestEpoch, churnLeft, epoch, left, _, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨rfl, rfl⟩ := computed
    simp
  | amount :: rest, earliestEpoch, churnLeft, epoch, left, first, computed => by
    simp only [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨⟨middle, middleLeft⟩, step, folded⟩ := computed
    have open_ : max earliestEpoch firstEpoch = earliestEpoch := by
      rw [UInt64.max_def]
      split
      · exact UInt64.le_antisymm first ‹_›
      · rfl
    obtain ⟨placed, spent, -⟩ := placeInChurnQueue_spend step
    rw [open_] at placed spent
    simp only [UInt64.lt_irrefl, ↓reduceIte] at spent
    obtain ⟨later, total⟩ := placeInChurnQueue_foldlM (UInt64.le_trans first placed) folded
    refine ⟨UInt64.le_trans placed later, ?_⟩
    have placed := UInt64.le_iff_toNat_le.mp placed
    have later := UInt64.le_iff_toNat_le.mp later
    have epochs : (middle.toNat - earliestEpoch.toNat) * perEpochChurn.toNat +
        (epoch.toNat - middle.toNat) * perEpochChurn.toNat =
          (epoch.toNat - earliestEpoch.toNat) * perEpochChurn.toNat := by
      rw [← Nat.add_mul]
      congr 1
      omega
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Amounts queued in turn, from an open epoch no earlier than the first epoch allowed.

The last amount takes an epoch no earlier than the open epoch at the start. -/
theorem placeInChurnQueue_foldlM_epoch
    {firstEpoch perEpochChurn earliestEpoch churnLeft epoch left :
    UInt64} {amounts : List UInt64} (first : firstEpoch ≤ earliestEpoch)
    (computed : amounts.foldlM (fun (queue : UInt64 × UInt64) amount =>
        placeInChurnQueue queue.1 firstEpoch perEpochChurn queue.2 amount)
      (earliestEpoch, churnLeft) = .ok (epoch, left)) :
    earliestEpoch ≤ epoch :=
  (placeInChurnQueue_foldlM first computed).1

/-- Amounts queued in turn, from an open epoch no earlier than the first epoch allowed.

The churn left at the end plus the amounts equals the churn left at the start.

Each epoch that the queue moves past adds one full churn to that sum. -/
theorem placeInChurnQueue_foldlM_spend
    {firstEpoch perEpochChurn earliestEpoch churnLeft epoch left :
    UInt64} {amounts : List UInt64} (first : firstEpoch ≤ earliestEpoch)
    (computed : amounts.foldlM (fun (queue : UInt64 × UInt64) amount =>
        placeInChurnQueue queue.1 firstEpoch perEpochChurn queue.2 amount)
      (earliestEpoch, churnLeft) = .ok (epoch, left)) :
    left.toNat + (amounts.map UInt64.toNat).sum =
      churnLeft.toNat + (epoch.toNat - earliestEpoch.toNat) * perEpochChurn.toNat :=
  (placeInChurnQueue_foldlM first computed).2

/-- Calls at varying rates spend at most the starting capacity plus a cap per epoch advanced.

The queue epoch never moves back.

A call whose first epoch is later resets the queue and drops the unspent capacity. -/
theorem placeInChurnQueue_window_le (cap : Nat) :
    ∀ (calls : List (UInt64 × UInt64 × UInt64)) (earliest available epoch left : UInt64),
      (∀ call ∈ calls, call.2.1.toNat ≤ cap) →
      calls.foldlM (fun (queue : UInt64 × UInt64) call =>
        placeInChurnQueue queue.1 call.1 call.2.1 queue.2 call.2.2) (earliest, available) =
          .ok (epoch, left) →
      earliest.toNat ≤ epoch.toNat ∧
        left.toNat + (calls.map fun c => c.2.2.toNat).sum ≤
          available.toNat + (epoch.toNat - earliest.toNat) * cap := by
  intro calls
  induction calls with
  | nil =>
    intro earliest available epoch left _ computed
    cases Except.ok.inj computed
    simp
  | cons call rest ih =>
    intro earliest available epoch left rates computed
    simp only [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨⟨middle, remaining⟩, queued, restOk⟩ := computed
    obtain ⟨placed, spent, _⟩ := placeInChurnQueue_spend queued
    have rate := rates call (by simp)
    have later := UInt64.le_iff_toNat_le.mp placed
    rw [UInt64.toNat_max] at later
    have firstLe : earliest.toNat ≤ middle.toNat := Nat.le_trans (Nat.le_max_left _ _) later
    obtain ⟨lastLe, tailBound⟩ := ih middle remaining epoch left
      (fun c hc => rates c (List.mem_cons_of_mem _ hc)) restOk
    have oneBound : remaining.toNat + call.2.2.toNat ≤
        available.toNat + (middle.toNat - earliest.toNat) * cap := by
      split at spent
      · rename_i reset
        have reset := UInt64.lt_iff_toNat_lt.mp reset
        rw [UInt64.toNat_max] at reset
        have distance : middle.toNat - max earliest.toNat call.1.toNat + 1 ≤
            middle.toNat - earliest.toNat := by omega
        rw [UInt64.toNat_max] at spent
        have product := Nat.mul_le_mul distance rate
        rw [Nat.add_mul, Nat.one_mul] at product
        omega
      · rw [UInt64.toNat_max] at spent
        have distance : middle.toNat - max earliest.toNat call.1.toNat ≤
            middle.toNat - earliest.toNat := by omega
        have product := Nat.mul_le_mul distance rate
        omega
    refine ⟨Nat.le_trans firstLe lastLe, ?_⟩
    have distance : epoch.toNat - earliest.toNat =
        (epoch.toNat - middle.toNat) + (middle.toNat - earliest.toNat) := by omega
    simp only [List.map_cons, List.sum_cons]
    rw [distance, Nat.add_mul]
    omega

/-- Amounts queued in turn take at most the churn left at the start of the queue.

Each epoch that the queue moves past allows one more full churn.

The epochs never move back, so the amounts placed up to an epoch are the first ones queued.

So the balance placed up to an epoch is at most the churn left, plus a full churn per later epoch.
-/
theorem placeInChurnQueue_foldlM_le {firstEpoch perEpochChurn earliestEpoch churnLeft epoch left :
    UInt64} {amounts : List UInt64}
    (computed : amounts.foldlM (fun (queue : UInt64 × UInt64) amount =>
        placeInChurnQueue queue.1 firstEpoch perEpochChurn queue.2 amount)
      (earliestEpoch, churnLeft) = .ok (epoch, left)) :
    (amounts.map UInt64.toNat).sum ≤
      churnLeft.toNat + (epoch.toNat - earliestEpoch.toNat) * perEpochChurn.toNat := by
  have calls := placeInChurnQueue_window_le perEpochChurn.toNat
    (amounts.map fun amount => (firstEpoch, perEpochChurn, amount)) earliestEpoch churnLeft
    epoch left (by simp) (by rw [List.foldlM_map]; exact computed)
  simp only [List.map_map, Function.comp_def] at calls
  have same : (amounts.map fun amount => amount.toNat) = amounts.map UInt64.toNat := rfl
  have spent := calls.2
  rw [same] at spent
  omega

/-- From Electra, the churn of the epoch succeeds exactly with a total and a nonzero quotient.

It is then the share of the total, raised to the least churn and rounded down to an increment. -/
theorem getBalanceChurnLimit_ok_iff {config : Config} {state : BeaconState preset fork}
    {churn : Gwei} :
    getBalanceChurnLimit config state = .ok churn ↔ ∃ total,
      getTotalActiveBalance state = .ok total ∧ config.CHURN_LIMIT_QUOTIENT ≠ 0 ∧
        churn = roundToIncrement preset
          (max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA (total / config.CHURN_LIMIT_QUOTIENT)) := by
  simp only [getBalanceChurnLimit, liftArith, bind_ok_iff, mapError_ok_iff, divChecked_ok_iff,
    pure, Except.pure, Except.ok.injEq]
  constructor
  · rintro ⟨total, totalOk, share, ⟨quotient, value⟩, rfl⟩
    exact ⟨total, totalOk, quotient, by rw [UInt64.toNat_inj.mp (value.trans
      (UInt64.toNat_div _ _).symm)]⟩
  · rintro ⟨total, totalOk, quotient, rfl⟩
    exact ⟨total, totalOk, _, ⟨quotient, UInt64.toNat_div _ _⟩, rfl⟩

/-- From Electra, with the total computed, the churn of the epoch fails on a zero quotient alone.

It then fails with a division by zero. -/
theorem getBalanceChurnLimit_eq_error_iff {config : Config} {state : BeaconState preset fork}
    {total : Gwei} (totalOk : getTotalActiveBalance state = .ok total) :
    getBalanceChurnLimit config state = .error (.arith .divisionByZero) ↔
      config.CHURN_LIMIT_QUOTIENT = 0 := by
  unfold getBalanceChurnLimit liftArith divChecked
  by_cases zero : config.CHURN_LIMIT_QUOTIENT = 0 <;>
    simp [totalOk, zero, bind, Except.bind, Except.mapError, pure, Except.pure]

/-- From Gloas, the churn of exits succeeds exactly with a total and a nonzero quotient.

It is then the share of the total, raised to the least churn and rounded down to an increment. -/
theorem getExitChurnLimit_ok_iff {config : Config} {state : BeaconState preset fork}
    {churn : Gwei} :
    getExitChurnLimit config state = .ok churn ↔ ∃ total,
      getTotalActiveBalance state = .ok total ∧ config.CHURN_LIMIT_QUOTIENT_GLOAS ≠ 0 ∧
        churn = roundToIncrement preset (max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA
          (total / config.CHURN_LIMIT_QUOTIENT_GLOAS)) := by
  simp only [getExitChurnLimit, liftArith, bind_ok_iff, mapError_ok_iff, divChecked_ok_iff,
    pure, Except.pure, Except.ok.injEq]
  constructor
  · rintro ⟨total, totalOk, share, ⟨quotient, value⟩, rfl⟩
    exact ⟨total, totalOk, quotient, by rw [UInt64.toNat_inj.mp (value.trans
      (UInt64.toNat_div _ _).symm)]⟩
  · rintro ⟨total, totalOk, quotient, rfl⟩
    exact ⟨total, totalOk, _, ⟨quotient, UInt64.toNat_div _ _⟩, rfl⟩

/-- From Gloas, with the total computed, the churn of exits fails on a zero quotient alone.

It then fails with a division by zero. -/
theorem getExitChurnLimit_eq_error_iff {config : Config} {state : BeaconState preset fork}
    {total : Gwei} (totalOk : getTotalActiveBalance state = .ok total) :
    getExitChurnLimit config state = .error (.arith .divisionByZero) ↔
      config.CHURN_LIMIT_QUOTIENT_GLOAS = 0 := by
  unfold getExitChurnLimit liftArith divChecked
  by_cases zero : config.CHURN_LIMIT_QUOTIENT_GLOAS = 0 <;>
    simp [totalOk, zero, bind, Except.bind, Except.mapError, pure, Except.pure]

/-- From Electra, with the total computed, the churn of consolidations fails on a zero quotient.

From Gloas the quotient is that of consolidations, and in Electra that of the whole churn.

It then fails with a division by zero. -/
theorem getConsolidationChurnLimit_eq_error_iff {config : Config}
    {state : BeaconState preset fork} {total : Gwei}
    (totalOk : getTotalActiveBalance state = .ok total) :
    getConsolidationChurnLimit config state = .error (.arith .divisionByZero) ↔
      (if .glamsterdam ≤ fork then config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT
        else config.CHURN_LIMIT_QUOTIENT) = 0 := by
  unfold getConsolidationChurnLimit getActivationExitChurnLimit getBalanceChurnLimit liftArith
    divChecked
  by_cases gloas : .glamsterdam ≤ fork
  · by_cases zero : config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT = 0 <;>
      simp [gloas, totalOk, zero, bind, Except.bind, Except.mapError, pure, Except.pure]
  · by_cases zero : config.CHURN_LIMIT_QUOTIENT = 0 <;>
      simp [gloas, totalOk, zero, bind, Except.bind, Except.mapError, pure, Except.pure]

/-- In Electra, the churns of consolidations and of activations and exits add up to the whole churn.
-/
theorem getConsolidationChurnLimit_add {config : Config} {state : BeaconState preset fork}
    {consolidation activationExit whole : Gwei} (before : fork < .glamsterdam)
    (consolidationOk : getConsolidationChurnLimit config state = .ok consolidation)
    (activationExitOk : getActivationExitChurnLimit config state = .ok activationExit)
    (wholeOk : getBalanceChurnLimit config state = .ok whole) :
    consolidation.toNat + activationExit.toNat = whole.toNat := by
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  simp only [getConsolidationChurnLimit, notGloas, ↓reduceIte, bind_ok_iff, wholeOk,
    activationExitOk, pure, Except.pure, Except.ok.injEq, exists_eq_left'] at consolidationOk
  simp only [getActivationExitChurnLimit, bind_ok_iff, wholeOk, pure, Except.pure,
    Except.ok.injEq, exists_eq_left'] at activationExitOk
  subst consolidationOk activationExitOk
  -- The churn of activations and exits is at most the whole churn.
  --
  -- So the consolidation churn, their difference, does not wrap.
  have le : min config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT whole ≤ whole := by
    rw [UInt64.min_def]
    split
    · assumption
    · exact UInt64.le_refl _
  rw [UInt64.toNat_sub_of_le _ _ le]
  have := UInt64.le_iff_toNat_le.mp le
  omega

/-- A balance rounded down to an increment is a whole number of increments. -/
theorem sub_mod_mod_self (balance increment : Gwei) :
    (balance - balance % increment) % increment = 0 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_mod, Base.Uint64.toNat_sub_mod]
  simpa using Nat.sub_mod_eq_zero_of_mod_eq (Nat.mod_mod _ _).symm

/-- A balance rounded down to an increment and capped is whole, when the cap is whole. -/
theorem min_sub_mod_mod_self {cap increment : Gwei} (balance : Gwei)
    (capAligned : cap % increment = 0) :
    min (balance - balance % increment) cap % increment = 0 := by
  rw [UInt64.min_def]
  split
  · exact sub_mod_mod_self _ _
  · exact capAligned

/-- From Gloas, the churn of exits is a whole number of effective balance increments. -/
theorem getExitChurnLimit_mod {config : Config} {state : BeaconState preset fork} {exit : Gwei}
    (computed : getExitChurnLimit config state = .ok exit) :
    exit % preset.EFFECTIVE_BALANCE_INCREMENT = 0 := by
  obtain ⟨_, _, _, rfl⟩ := getExitChurnLimit_ok_iff.mp computed
  exact sub_mod_mod_self _ _

/-- From Gloas, the churn of activations is the churn of exits up to its maximum. -/
theorem getActivationChurnLimit_of_exit {config : Config} {state : BeaconState preset fork}
    {exit : Gwei} (exitOk : getExitChurnLimit config state = .ok exit) :
    getActivationChurnLimit config state =
      .ok (min config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS exit) := by
  simp only [getActivationChurnLimit, exitOk, bind, Except.bind, pure, Except.pure]

/-- From Gloas, the pending deposits take the churn of activations. -/
theorem depositChurnLimitAtFork_of_gloas {config : Config} {state : BeaconState preset fork}
    (gloas : .glamsterdam ≤ fork) :
    depositChurnLimitAtFork config state = getActivationChurnLimit config state := by
  simp only [depositChurnLimitAtFork, gloas, ↓reduceIte]

/-- Before Gloas, the pending deposits take the churn that activations and exits share. -/
theorem depositChurnLimitAtFork_of_lt {config : Config} {state : BeaconState preset fork}
    (before : fork < .glamsterdam) :
    depositChurnLimitAtFork config state = getActivationExitChurnLimit config state := by
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  simp only [depositChurnLimitAtFork, notGloas, ↓reduceIte]

/-- From Electra, a churn of deposits that succeeds divides by a quotient that is not 0.

From Gloas it is the quotient of exits, and before it the quotient of the whole churn. -/
theorem churnQuotient_ne_zero_of_depositChurnLimitAtFork {config : Config}
    {state : BeaconState preset fork} {churn : Gwei}
    (computed : depositChurnLimitAtFork config state = .ok churn) :
    (if .glamsterdam ≤ fork then config.CHURN_LIMIT_QUOTIENT_GLOAS
      else config.CHURN_LIMIT_QUOTIENT) ≠ 0 := by
  unfold depositChurnLimitAtFork at computed
  split at computed <;> rename_i gloas <;> simp only [gloas, ↓reduceIte]
  · simp only [getActivationChurnLimit, bind_ok_iff] at computed
    obtain ⟨_, exitOk, -⟩ := computed
    obtain ⟨_, -, quotient, -⟩ := getExitChurnLimit_ok_iff.mp exitOk
    exact quotient
  · simp only [getActivationExitChurnLimit, bind_ok_iff] at computed
    obtain ⟨_, wholeOk, -⟩ := computed
    obtain ⟨_, -, quotient, -⟩ := getBalanceChurnLimit_ok_iff.mp wholeOk
    exact quotient

/-- From Electra: the values of an exit placed in the queue of exits. -/
structure ExitChurnRun (config : Config) (state : BeaconState preset fork)
    (electra : .pectra ≤ fork) (exitBalance : Gwei) where
  /-- The first epoch at which an exit may leave. -/
  firstEpoch : Epoch
  /-- The first epoch is the current epoch plus one plus the seed lookahead. -/
  firstEpochOk : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok firstEpoch
  /-- The churn of one epoch that exits take. -/
  perEpochChurn : Gwei
  /-- The churn is the exit churn limit of the state.

  From Gloas it is the churn of exits alone.

  Before Gloas exits share it with activations. -/
  perEpochChurnOk : exitChurnLimitAtFork config state = .ok perEpochChurn
  /-- The epoch at which the exit leaves.

  The result also records it as the earliest exit epoch of the state. -/
  epoch : Epoch
  /-- The churn left in that epoch. -/
  left : Gwei
  /-- The queue of exits places the balance at the epoch, with the churn left. -/
  placed : placeInChurnQueue (state.earliestExitEpoch electra) firstEpoch perEpochChurn
    (state.exitBalanceToConsume electra) exitBalance = .ok (epoch, left)

/-- From Electra: the state with the churn of an exit spent, and the epoch of the exit. -/
abbrev ExitChurnRun.result {config : Config} {state : BeaconState preset fork}
    {electra : .pectra ≤ fork} {exitBalance : Gwei}
    (run : ExitChurnRun config state electra exitBalance) : BeaconState preset fork × Epoch :=
  ({ state with
    exitBalanceToConsume := fun _ => run.left
    earliestExitEpoch := fun _ => run.epoch }, run.epoch)

/-- From Electra: an exit that succeeds returns the result of a run through the queue of exits.

The run takes the first epoch and the churn of exits, and the queue places the exit. -/
theorem computeExitEpochAndUpdateChurn_steps {config : Config}
    {state : BeaconState preset fork} {electra : .pectra ≤ fork} {exitBalance : Gwei}
    {out : BeaconState preset fork × Epoch}
    (computed : computeExitEpochAndUpdateChurn config state electra exitBalance = .ok out) :
    ∃ run : ExitChurnRun config state electra exitBalance, out = run.result := by
  simp only [computeExitEpochAndUpdateChurn, bind_ok_iff, liftArith, mapError_ok_iff, pure,
    Except.pure, Except.ok.injEq] at computed
  obtain ⟨firstEpoch, firstEpochOk, perEpochChurn, perEpochChurnOk, ⟨epoch, left⟩, placed,
    rfl⟩ := computed
  exact ⟨⟨firstEpoch, firstEpochOk, perEpochChurn, perEpochChurnOk, epoch, left, placed⟩, rfl⟩

/-- From Electra: given a run through the queue, an exit succeeds and returns its result. -/
theorem computeExitEpochAndUpdateChurn_eq_result {config : Config}
    {state : BeaconState preset fork} {electra : .pectra ≤ fork} {exitBalance : Gwei}
    (run : ExitChurnRun config state electra exitBalance) :
    computeExitEpochAndUpdateChurn config state electra exitBalance = .ok run.result := by
  simp only [computeExitEpochAndUpdateChurn, liftArith, Except.mapError, run.firstEpochOk,
    run.perEpochChurnOk, run.placed, bind, Except.bind, pure, Except.pure]

/-- From Electra: the values of a consolidation placed in the queue of consolidations. -/
structure ConsolidationChurnRun (config : Config) (state : BeaconState preset fork)
    (electra : .pectra ≤ fork) (consolidationBalance : Gwei) where
  /-- The first epoch at which a consolidation may take effect. -/
  firstEpoch : Epoch
  /-- The first epoch is the current epoch plus one plus the seed lookahead. -/
  firstEpochOk : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok firstEpoch
  /-- The churn of consolidations of one epoch. -/
  perEpochChurn : Gwei
  /-- The churn of consolidations is the consolidation churn limit of the state. -/
  perEpochChurnOk : getConsolidationChurnLimit config state = .ok perEpochChurn
  /-- The epoch at which the consolidation takes effect.

  The result also records it as the earliest consolidation epoch of the state. -/
  epoch : Epoch
  /-- The churn left in that epoch. -/
  left : Gwei
  /-- The queue of consolidations places the balance at the epoch, with the churn left. -/
  placed : placeInChurnQueue (state.earliestConsolidationEpoch electra) firstEpoch perEpochChurn
    (state.consolidationBalanceToConsume electra) consolidationBalance = .ok (epoch, left)

/-- From Electra: the state with the churn of a consolidation spent, and its epoch. -/
abbrev ConsolidationChurnRun.result {config : Config} {state : BeaconState preset fork}
    {electra : .pectra ≤ fork} {consolidationBalance : Gwei}
    (run : ConsolidationChurnRun config state electra consolidationBalance) :
    BeaconState preset fork × Epoch :=
  ({ state with
    consolidationBalanceToConsume := fun _ => run.left
    earliestConsolidationEpoch := fun _ => run.epoch }, run.epoch)

/-- From Electra: a consolidation that succeeds returns the result of a run through its queue.

The run takes the first epoch and the churn of consolidations, and the queue places the balance. -/
theorem computeConsolidationEpochAndUpdateChurn_steps {config : Config}
    {state : BeaconState preset fork} {electra : .pectra ≤ fork} {consolidationBalance : Gwei}
    {out : BeaconState preset fork × Epoch}
    (computed : computeConsolidationEpochAndUpdateChurn config state electra
      consolidationBalance = .ok out) :
    ∃ run : ConsolidationChurnRun config state electra consolidationBalance,
      out = run.result := by
  simp only [computeConsolidationEpochAndUpdateChurn, bind_ok_iff, liftArith, mapError_ok_iff,
    pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨firstEpoch, firstEpochOk, perEpochChurn, perEpochChurnOk, ⟨epoch, left⟩, placed,
    rfl⟩ := computed
  exact ⟨⟨firstEpoch, firstEpochOk, perEpochChurn, perEpochChurnOk, epoch, left, placed⟩, rfl⟩

/-- From Electra: given a run through its queue, a consolidation succeeds and returns its result. -/
theorem computeConsolidationEpochAndUpdateChurn_eq_result {config : Config}
    {state : BeaconState preset fork} {electra : .pectra ≤ fork} {consolidationBalance : Gwei}
    (run : ConsolidationChurnRun config state electra consolidationBalance) :
    computeConsolidationEpochAndUpdateChurn config state electra consolidationBalance =
      .ok run.result := by
  simp only [computeConsolidationEpochAndUpdateChurn, liftArith, Except.mapError,
    run.firstEpochOk, run.perEpochChurnOk, run.placed, bind, Except.bind, pure, Except.pure]

/-- The churn update of an exit records its epoch as the earliest open one. -/
theorem computeExitEpochAndUpdateChurn_earliest {config : Config}
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork} {exitBalance : Gwei}
    {epoch : Epoch}
    (computed :
      computeExitEpochAndUpdateChurn config state electra exitBalance = .ok (after, epoch)) :
    after.earliestExitEpoch electra = epoch ∧ after.validators = state.validators ∧
      after.balances = state.balances := by
  -- The result is a pair, so the equation is taken apart by its components.
  obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps computed
  exact ⟨rfl, rfl, rfl⟩

/-- The churn update of a consolidation records its epoch as the earliest open one. -/
theorem computeConsolidationEpochAndUpdateChurn_earliest {config : Config}
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork} {balance : Gwei}
    {epoch : Epoch}
    (computed :
      computeConsolidationEpochAndUpdateChurn config state electra balance = .ok (after, epoch)) :
    after.earliestConsolidationEpoch electra = epoch ∧ after.validators = state.validators ∧
      after.balances = state.balances := by
  obtain ⟨_, ⟨⟩⟩ := computeConsolidationEpochAndUpdateChurn_steps computed
  exact ⟨rfl, rfl, rfl⟩

/-- An exit from Electra leaves no earlier than the first epoch an exit may take.

That epoch is the current epoch plus one plus the seed lookahead.

The exit also leaves no earlier than the earliest exit epoch of the state. -/
theorem computeExitEpochAndUpdateChurn_first {config : Config}
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork} {exitBalance : Gwei}
    {epoch : Epoch}
    (computed :
      computeExitEpochAndUpdateChurn config state electra exitBalance = .ok (after, epoch)) :
    (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ epoch.toNat ∧
      state.earliestExitEpoch electra ≤ epoch := by
  obtain ⟨run, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps computed
  -- The first epoch of the run is the current epoch plus one plus the seed lookahead.
  have first := (computeActivationExitEpoch_ok_iff.mp run.firstEpochOk).2
  have placed := UInt64.le_iff_toNat_le.mp (placeInChurnQueue_spend run.placed).1
  rw [UInt64.max_def] at placed
  split at placed <;> rename_i order <;> simp only [UInt64.le_iff_toNat_le] at order ⊢ <;>
    omega

/-- A consolidation from Electra lands no earlier than the first epoch an exit may take.

That epoch is the current epoch plus one plus the seed lookahead.

It also lands no earlier than the earliest consolidation epoch of the state. -/
theorem computeConsolidationEpochAndUpdateChurn_first {config : Config}
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork} {balance : Gwei}
    {epoch : Epoch}
    (computed :
      computeConsolidationEpochAndUpdateChurn config state electra balance = .ok (after, epoch)) :
    (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ epoch.toNat ∧
      state.earliestConsolidationEpoch electra ≤ epoch := by
  obtain ⟨run, ⟨⟩⟩ := computeConsolidationEpochAndUpdateChurn_steps computed
  -- The first epoch of the run is the current epoch plus one plus the seed lookahead.
  have first := (computeActivationExitEpoch_ok_iff.mp run.firstEpochOk).2
  have placed := UInt64.le_iff_toNat_le.mp (placeInChurnQueue_spend run.placed).1
  rw [UInt64.max_def] at placed
  split at placed <;> rename_i order <;> simp only [UInt64.le_iff_toNat_le] at order ⊢ <;>
    omega

/-- An amount rounded down to whole increments has the value of the rounded amount. -/
theorem toNat_roundToIncrement (preset : Preset) (amount : Gwei) :
    (roundToIncrement preset amount).toNat =
      amount.toNat - amount.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
  unfold roundToIncrement
  rw [Base.Uint64.toNat_sub_mod]

/-- Rounding down to an increment keeps the order of two amounts. -/
private theorem roundDown_mono {a b : Nat} (le : a ≤ b) :
    a - a % preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
      b - b % preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
  have split := Nat.div_add_mod a preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  have other := Nat.div_add_mod b preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  have quotients := Nat.mul_le_mul_left preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    (Nat.div_le_div_right (c := preset.EFFECTIVE_BALANCE_INCREMENT.toNat) le)
  omega

/-- From Gloas, a ceiling `wide` on the total active balance bounds the exit churn of a state.

The bound is the exit churn of EIP-8061 at `wide`, rounded down to an increment. -/
theorem exitChurnLimitAtFork_le_of_total {config : Config} {s : BeaconState preset fork}
    (gloas : .glamsterdam ≤ fork) {rate : Gwei} (wide : Nat)
    (band : ∀ t : Gwei, getTotalActiveBalance s = .ok t → t.toNat ≤ wide)
    (computed : exitChurnLimitAtFork config s = .ok rate) :
    rate.toNat ≤ max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat
        (wide / config.CHURN_LIMIT_QUOTIENT_GLOAS.toNat) -
      max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat
        (wide / config.CHURN_LIMIT_QUOTIENT_GLOAS.toNat) %
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
  simp only [exitChurnLimitAtFork, gloas, ↓reduceIte] at computed
  obtain ⟨total, read, -, rfl⟩ := getExitChurnLimit_ok_iff.mp computed
  rw [toNat_roundToIncrement, UInt64.toNat_max, UInt64.toNat_div]
  have share :=
    Nat.div_le_div_right (c := config.CHURN_LIMIT_QUOTIENT_GLOAS.toNat) (band total read)
  exact roundDown_mono (by omega)

/-- A share of a total, raised to the least churn and rounded down to an increment, is bounded.

When the least churn is at least one increment, so is the share.

The share is at most the least churn plus the total. -/
theorem roundToIncrement_share_bounds {config : Config} (total quotient : Gwei)
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT)
    (minimum : preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA) :
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
        (roundToIncrement preset (max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA
          (total / quotient))).toNat ∧
      (roundToIncrement preset (max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA
          (total / quotient))).toNat ≤
        config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat + total.toNat := by
  rw [toNat_roundToIncrement, UInt64.toNat_max, UInt64.toNat_div]
  have positive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    UInt64.lt_iff_toNat_lt.mp increment
  have minimum := UInt64.le_iff_toNat_le.mp minimum
  have share := Nat.div_le_self total.toNat quotient.toNat
  have amountLower : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
      max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat (total.toNat / quotient.toNat) := by
    omega
  have amountUpper : max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat
      (total.toNat / quotient.toNat) ≤
        config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat + total.toNat := by
    omega
  generalize max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat (total.toNat / quotient.toNat) =
    amount at *
  have split := Nat.mod_add_div amount preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  have whole : 1 ≤ amount / preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    (Nat.le_div_iff_mul_le positive).mpr (by omega)
  have lower : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
      amount - amount % preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
    have := Nat.le_mul_of_pos_right preset.EFFECTIVE_BALANCE_INCREMENT.toNat whole
    omega
  exact ⟨lower, Nat.le_trans (Nat.sub_le _ _) amountUpper⟩

/-- Epochs of a churn of at least one increment hold an amount plus less than one churn.

Then there are at most the amount in increments, plus one. -/
theorem epochs_le_div_add_one {epochs churn increment left amount : Nat}
    (positive : 0 < increment) (least : increment ≤ churn)
    (spent : epochs * churn ≤ left + amount) (below : left < churn) :
    epochs ≤ amount / increment + 1 := by
  cases epochs with
  | zero => exact Nat.zero_le _
  | succ epochs =>
    rw [Nat.add_mul, Nat.one_mul] at spent
    have scaled := Nat.mul_le_mul_left epochs least
    have bounded : epochs * increment ≤ amount := by omega
    have := (Nat.le_div_iff_mul_le positive).mpr bounded
    omega

end EthLib.Consensus
